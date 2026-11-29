--// MMV Bomb Recolor: Gold Bomb / Prank Bomb texture recolor (pixel remap via EditableImage on a MeshPart overlay)
local Players = game:GetService("Players")
local AssetService = game:GetService("AssetService")
local UserInputService = game:GetService("UserInputService")
local RunService = game:GetService("RunService")
local GuiService = game:GetService("GuiService")

local ENV = (getgenv and getgenv()) or _G
if ENV.__MMV_BombRecolor then
	pcall(ENV.__MMV_BombRecolor.Unload)
end

---------------------------------------------------------------------
-- Config (texture ids verified live in MMV, PlaceId 113882854711551)
---------------------------------------------------------------------
local KINDS = {
	Gold = { title = "GOLD BOMB", short = "gold", textureId = "111999858263148" },
	Fake = { title = "PRANK BOMB", short = "prank", textureId = "104516981" }, -- the in-game tool is called FakeBomb
}
local KIND_ORDER = { "Gold", "Fake" }

-- base/dark/light are the three stops of the gradient the texture luminance is mapped onto.
-- dark/light are optional (derived from base). perKind overrides the stops for one bomb only.
-- onlyFor limits a colour to one tab. rainbow = static rainbow texture (hue by position, shading from the original texture).
local COLOURS = {
	{ name = "Red", base = { 198, 25, 25 } },
	{ name = "Green", base = { 35, 172, 62 } },
	{
		name = "Orange",
		base = { 224, 123, 18 },
		perKind = { Gold = { base = { 224, 70, 0 }, dark = { 40, 12, 0 }, light = { 224, 132, 62 } } },
	},
	{ name = "Blue", base = { 35, 88, 224 } },
	{ name = "White", base = { 221, 221, 221 }, dark = { 28, 28, 28 }, light = { 240, 240, 240 } },
	{ name = "Black", base = { 16, 16, 16 }, dark = { 0, 0, 0 }, light = { 78, 78, 78 } },
	{ name = "Cyan", base = { 18, 189, 202 } },
	{ name = "Purple", base = { 132, 44, 202 } },
	{ name = "Pink", base = { 224, 92, 163 } },
	{ name = "Gold", base = { 211, 158, 18 }, dark = { 44, 28, 0 }, light = { 224, 208, 123 }, onlyFor = "Fake" },
	{ name = "Rainbow", base = { 170, 60, 200 }, rainbow = true }, -- base only feeds the label colour and the solid-tint fallback
}

local TOGGLE_KEY = Enum.KeyCode.RightShift
local LUM_BODY_MIN, LUM_BODY_MAX = 25, 230 -- luminance range used to find the "body tone" pivot
local DARK_FACTOR, LIGHT_MIX = 0.10, 0.66
local HIDDEN_SCALE = Vector3.new(0.001, 0.001, 0.001) -- hides the original SpecialMesh while the overlay is shown
local DRAG_THRESHOLD = 6 -- pixels before a press on the bubble counts as a drag instead of a click
local RETIRE_DELAY = 2 -- seconds before a replaced custom-colour image is destroyed
local RAINBOW_SAT, RAINBOW_VAL = 0.9, 0.85
local RAINBOW_BANDS = 1 -- how many full hue cycles run across the texture diagonal (uncalibrated: UV layout unknown)
local STAR_COUNT = 36
local LIVE_APPLY_INTERVAL = 0.25 -- seconds between live bomb updates while dragging in the hue box (0 = apply on release only)
local SLICE_BUDGET = 0.008 -- seconds of background work (scan / texture prep) per frame before yielding

local KIND_BY_TEXTURE = {}
for kind, info in pairs(KINDS) do
	KIND_BY_TEXTURE[info.textureId] = kind
end

---------------------------------------------------------------------
-- State / cleanup
---------------------------------------------------------------------
local unloaded = false
local conns = {}
local tracked = {} -- [Instance] = { kind, isMeshPart, original, origScale, overlay, busy, dirty, conns }
local cache = {} -- ["Kind:ColourName"] = { image, content }
-- decoded source textures survive re-execution, so the second run skips the asset download and decode
local sources = ENV.__MMV_BombRecolorSources -- [kind] = { size, pixels, lum, count, pivot, textureId }
if type(sources) ~= "table" then
	sources = {}
	ENV.__MMV_BombRecolorSources = sources
end
local loadWaiters = {} -- [kind] = { threads } while a decode is in flight (this run only)
local meshTemplates = {} -- [meshId] = MeshPart
local selected = { Gold = nil, Fake = nil } -- colour tables
local activeKind = "Gold"
local minimised = false
local hidden = false
local refreshUI = function() end
local pickerHue, pickerSat, pickerVal = 0, 1, 1 -- HSV 0-1

local function log(...)
	print("[BombRecolor]", ...)
end

local function connect(signal, fn)
	local c = signal:Connect(fn)
	conns[#conns + 1] = c
	return c
end

local function colourAvailable(kind, colour)
	return colour.onlyFor == nil or colour.onlyFor == kind
end

local function parseHex(text)
	local s = tostring(text):gsub("%s", "")
	s = s:gsub("^#", "")
	if #s == 3 then
		s = s:gsub(".", function(c)
			return c .. c
		end)
	end
	if #s ~= 6 or not s:match("^%x+$") then
		return nil
	end
	return tonumber(s:sub(1, 2), 16), tonumber(s:sub(3, 4), 16), tonumber(s:sub(5, 6), 16)
end

local function makeCustom(r, g, b)
	return { name = string.format("#%02X%02X%02X", r, g, b), base = { r, g, b }, custom = true }
end

---------------------------------------------------------------------
-- HSV helpers
---------------------------------------------------------------------
local function rgbToHsv(r, g, b)
	r, g, b = r / 255, g / 255, b / 255
	local maxc = math.max(r, g, b)
	local minc = math.min(r, g, b)
	local v = maxc
	local d = maxc - minc
	local s = maxc == 0 and 0 or d / maxc
	local h = 0
	if d ~= 0 then
		if maxc == r then
			h = (g - b) / d + (g < b and 6 or 0)
		elseif maxc == g then
			h = (b - r) / d + 2
		else
			h = (r - g) / d + 4
		end
		h = h / 6
	end
	return h, s, v
end

local function hsvToRgb(h, s, v)
	h = h % 1
	local i = math.floor(h * 6)
	local f = h * 6 - i
	local p = v * (1 - s)
	local q = v * (1 - f * s)
	local t = v * (1 - (1 - f) * s)
	local r, g, b
	if i == 0 then
		r, g, b = v, t, p
	elseif i == 1 then
		r, g, b = q, v, p
	elseif i == 2 then
		r, g, b = p, v, t
	elseif i == 3 then
		r, g, b = p, q, v
	elseif i == 4 then
		r, g, b = t, p, v
	else
		r, g, b = v, p, q
	end
	return math.clamp(math.floor(r * 255 + 0.5), 0, 255),
		math.clamp(math.floor(g * 255 + 0.5), 0, 255),
		math.clamp(math.floor(b * 255 + 0.5), 0, 255)
end

-- full hue spectrum as a ColorSequence (stops every 60 degrees, so it matches hsvToRgb exactly)
local function spectrum(sat, val)
	local keys = {}
	for i = 0, 6 do
		local r, g, b = hsvToRgb(i / 6, sat, val)
		keys[#keys + 1] = ColorSequenceKeypoint.new(i / 6, Color3.fromRGB(r, g, b))
	end
	return ColorSequence.new(keys)
end

---------------------------------------------------------------------
-- Texture helpers
---------------------------------------------------------------------
local function readTextureId(inst)
	local ok, v = pcall(function()
		return inst:IsA("MeshPart") and inst.TextureID or inst.TextureId
	end)
	return ok and tostring(v) or ""
end

local function numericId(s)
	return s:match("(%d+)%s*$")
end

local function hasObjectContent(inst)
	local ok, c = pcall(function()
		return inst.TextureContent
	end)
	return ok and c.SourceType == Enum.ContentSourceType.Object
end

local function decodeSource(kind)
	local textureId = KINDS[kind].textureId
	local img = AssetService:CreateEditableImageAsync(Content.fromUri("rbxassetid://" .. textureId))
	local size = img.Size
	local pixels = img:ReadPixelsBuffer(Vector2.zero, size)
	img:Destroy()
	local count = size.X * size.Y
	local lum = buffer.create(count)
	local hist = table.create(256, 0)
	for i = 0, count - 1 do
		local o = i * 4
		local l = (buffer.readu8(pixels, o) * 77 + buffer.readu8(pixels, o + 1) * 150 + buffer.readu8(pixels, o + 2) * 29) // 256
		buffer.writeu8(lum, i, l)
		hist[l + 1] += 1
	end
	local total = 0
	for l = LUM_BODY_MIN, LUM_BODY_MAX do
		total += hist[l + 1]
	end
	local pivot = 128
	if total > 0 then
		local acc = 0
		for l = LUM_BODY_MIN, LUM_BODY_MAX do
			acc += hist[l + 1]
			if acc >= total / 2 then
				pivot = l
				break
			end
		end
	end
	return { size = size, pixels = pixels, lum = lum, count = count, pivot = pivot, textureId = textureId }
end

-- one decode per kind; anyone who asks while it is in flight is resumed the moment it finishes (no polling)
local function loadSource(kind)
	local textureId = KINDS[kind].textureId
	local done = sources[kind]
	if done and done.textureId == textureId then
		return done
	end
	local waiters = loadWaiters[kind]
	if waiters then
		waiters[#waiters + 1] = coroutine.running()
		coroutine.yield()
		done = sources[kind]
		if done and done.textureId == textureId then
			return done
		end
		error("texture load failed", 0)
	end
	waiters = {}
	loadWaiters[kind] = waiters
	local ok, result = pcall(decodeSource, kind)
	loadWaiters[kind] = nil
	if ok then
		sources[kind] = result
	end
	for _, thread in ipairs(waiters) do
		task.spawn(thread)
	end
	if not ok then
		error(result, 0)
	end
	return result
end

-- 256-entry luminance -> colour table, packed as little-endian u32 (R | G<<8 | B<<16, alpha byte left at 0)
local function buildLut(colour, pivot)
	local base = colour.base
	local lumBase = (0.299 * base[1] + 0.587 * base[2] + 0.114 * base[3]) / 255
	-- very light bases keep a near-black shadow stop, very dark bases keep a restrained highlight stop
	local darkFactor = lumBase > 0.85 and 0.15 or DARK_FACTOR
	local lightMix = lumBase < 0.15 and 0.25 or LIGHT_MIX
	local dark = colour.dark or { base[1] * darkFactor, base[2] * darkFactor, base[3] * darkFactor }
	local light = colour.light
		or {
			base[1] + (255 - base[1]) * lightMix,
			base[2] + (255 - base[2]) * lightMix,
			base[3] + (255 - base[3]) * lightMix,
		}
	local lut = buffer.create(256 * 4)
	for l = 0, 255 do
		local from, to, t
		if l <= pivot then
			from, to, t = dark, base, (pivot > 0) and (l / pivot) or 1
		else
			from, to, t = base, light, (l - pivot) / math.max(1, 255 - pivot)
		end
		local r = math.clamp(math.floor(from[1] + (to[1] - from[1]) * t + 0.5), 0, 255)
		local g = math.clamp(math.floor(from[2] + (to[2] - from[2]) * t + 0.5), 0, 255)
		local b = math.clamp(math.floor(from[3] + (to[3] - from[3]) * t + 0.5), 0, 255)
		buffer.writeu32(lut, l * 4, r + g * 256 + b * 65536)
	end
	return lut
end

-- Rainbow texture: hue runs along the texture diagonal, brightness comes from the original texture's luminance
local RAINBOW_SHADE = { base = { 240, 240, 240 }, dark = { 30, 30, 30 }, light = { 255, 255, 255 } }

local function buildRainbowPixels(src)
	local w, h = src.size.X, src.size.Y
	local span = w + h - 1
	local hr, hg, hb = table.create(span), table.create(span), table.create(span)
	for i = 0, span - 1 do
		hr[i + 1], hg[i + 1], hb[i + 1] = hsvToRgb(RAINBOW_BANDS * i / span, RAINBOW_SAT, RAINBOW_VAL)
	end
	local shadeLut = buildLut(RAINBOW_SHADE, src.pivot)
	local shade = table.create(256)
	for l = 0, 255 do
		shade[l + 1] = buffer.readu8(shadeLut, l * 4) -- grey ramp, so any channel works
	end
	local pixels, lum = src.pixels, src.lum
	local out = buffer.create(src.count * 4)
	local band = bit32.band
	local readu8, readu32, writeu32 = buffer.readu8, buffer.readu32, buffer.writeu32
	for y = 0, h - 1 do
		for x = 0, w - 1 do
			local i = y * w + x
			local o = i * 4
			local sh = shade[readu8(lum, i) + 1]
			local k = x + y + 1
			writeu32(
				out,
				o,
				band(readu32(pixels, o), 0xFF000000) + (hr[k] * sh // 255) + (hg[k] * sh // 255) * 256 + (hb[k] * sh // 255) * 65536
			)
		end
	end
	return out
end

local useTintFallback = false -- set true if Content.fromObject is broken in this environment

local function getImage(kind, colour)
	local key = kind .. ":" .. colour.name
	local hit = cache[key]
	if hit then
		return hit
	end

	-- If we already know Content.fromObject is broken, skip straight to tint mode
	if useTintFallback then
		hit = { tintOnly = true, colour = colour }
		cache[key] = hit
		return hit
	end

	local src = loadSource(kind)
	hit = cache[key]
	if hit then
		return hit
	end

	local out
	if colour.rainbow then
		out = buildRainbowPixels(src)
	else
		local ramp = (colour.perKind and colour.perKind[kind]) or colour
		local lut = buildLut(ramp, src.pivot)
		local pixels, lum = src.pixels, src.lum
		out = buffer.create(src.count * 4)
		local band, bor = bit32.band, bit32.bor
		local readu8, readu32, writeu32 = buffer.readu8, buffer.readu32, buffer.writeu32
		-- one u32 read of the source pixel keeps its alpha, one LUT read supplies the new RGB
		for i = 0, src.count - 1 do
			local o = i * 4
			writeu32(out, o, bor(band(readu32(pixels, o), 0xFF000000), readu32(lut, readu8(lum, i) * 4)))
		end
	end

	local ok, result = pcall(function()
		local image = AssetService:CreateEditableImage({ Size = src.size })
		image:WritePixelsBuffer(Vector2.zero, src.size, out)
		local content = Content.fromObject(image)
		return { image = image, content = content }
	end)

	if ok and result and result.content then
		cache[key] = result
		return result
	end

	-- Content.fromObject failed: switch permanently to simple tint mode so the script never errors again
	useTintFallback = true
	log("EditableImage Content not supported, using solid tint fallback")
	hit = { tintOnly = true, colour = colour }
	cache[key] = hit
	return hit
end

---------------------------------------------------------------------
-- Applying to meshes
-- SpecialMesh does not render an EditableImage, so the recolored texture is drawn on a MeshPart
-- (same mesh, native size * SpecialMesh.Scale) welded to the Handle; the original mesh is scaled to nothing.
-- A bomb that is already a MeshPart gets the texture assigned directly.
---------------------------------------------------------------------
local function isOurs(inst, entry)
	if not entry or entry.tintOnly then
		return false
	end
	local ok, c = pcall(function()
		return inst.TextureContent
	end)
	return ok and c.SourceType == Enum.ContentSourceType.Object and c.Object == entry.image
end

local function untrack(inst)
	local rec = tracked[inst]
	if not rec then
		return
	end
	for _, c in ipairs(rec.conns) do
		c:Disconnect()
	end
	-- restore original colour if we tinted
	if rec.origColor then
		pcall(function()
			local part = rec.isMeshPart and inst or inst.Parent
			if part and part:IsA("BasePart") then
				part.Color = rec.origColor
			end
			if rec.overlay and rec.overlay.Parent then
				rec.overlay.Color = Color3.new(1, 1, 1)
			end
		end)
	end
	tracked[inst] = nil
end

local function buildOverlay(inst, rec)
	local part = inst.Parent
	assert(part and part:IsA("BasePart"), "mesh parent is not a part")
	local meshId = numericId(tostring(inst.MeshId))
	assert(meshId, "bomb mesh has no mesh id")
	local template = meshTemplates[meshId]
	if not template then
		template = AssetService:CreateMeshPartAsync(Content.fromUri("rbxassetid://" .. meshId))
		meshTemplates[meshId] = template
	end
	assert(inst:IsDescendantOf(game) and not unloaded, "bomb removed while building overlay")
	local scale = inst.Scale
	local mp = template:Clone()
	mp.Name = "BombRecolorVisual"
	mp.Anchored = false
	mp.CanCollide = false
	mp.CanTouch = false
	mp.CanQuery = false
	mp.Massless = true
	mp.Color = Color3.new(1, 1, 1)
	mp.Size = template.Size * scale
	mp.Transparency = part.Transparency
	mp.CFrame = part.CFrame * CFrame.new(inst.Offset)
	mp.Parent = part
	local weld = Instance.new("WeldConstraint")
	weld.Part0 = part
	weld.Part1 = mp
	weld.Parent = mp
	rec.origScale = scale
	inst.Scale = HIDDEN_SCALE
	rec.overlay = mp
	rec.conns[#rec.conns + 1] = part:GetPropertyChangedSignal("Transparency"):Connect(function()
		if mp.Parent then
			mp.Transparency = part.Transparency
		end
	end)
end

local function applyTint(inst, rec, colour)
	local base = colour.base
	local c3 = Color3.fromRGB(base[1], base[2], base[3])
	if rec.isMeshPart then
		if not rec.origColor then
			rec.origColor = inst.Color
		end
		inst.Color = c3
	else
		local part = inst.Parent
		if part and part:IsA("BasePart") then
			if not rec.origColor then
				rec.origColor = part.Color
			end
			part.Color = c3
		end
		if rec.overlay and rec.overlay.Parent then
			rec.overlay.Color = c3
		end
	end
end

-- puts one tracked bomb back to the original look (texture / mesh scale / colour), keeps it tracked
local function restoreRec(inst, rec)
	pcall(function()
		if rec.isMeshPart then
			if rec.original then
				inst.TextureContent = rec.original
			end
			if rec.origColor then
				inst.Color = rec.origColor
			end
		else
			if rec.overlay then
				rec.overlay:Destroy()
			end
			if rec.origScale then
				inst.Scale = rec.origScale
			end
			if rec.origColor and inst.Parent and inst.Parent:IsA("BasePart") then
				inst.Parent.Color = rec.origColor
			end
		end
	end)
	rec.overlay, rec.origScale, rec.origColor = nil, nil, nil
end

local function applyTo(inst)
	local rec = tracked[inst]
	if unloaded or not rec or not selected[rec.kind] then
		return
	end
	if not inst:IsDescendantOf(game) then
		untrack(inst)
		return
	end
	if rec.busy then
		rec.dirty = true
		return
	end
	rec.busy = true
	repeat
		rec.dirty = false
		local colour = selected[rec.kind]
		if not colour then
			break
		end
		local ok, err = pcall(function()
			local entry = getImage(rec.kind, colour)
			if not selected[rec.kind] then
				return -- reset while the texture was still loading
			end

			if entry.tintOnly then
				-- Simple solid-colour tint (works in every executor)
				applyTint(inst, rec, entry.colour or colour)
				return
			end

			-- Full EditableImage texture remap
			if rec.isMeshPart then
				if
					not isOurs(inst, entry)
					and (numericId(readTextureId(inst)) == KINDS[rec.kind].textureId or hasObjectContent(inst))
				then
					inst.TextureContent = entry.content
				end
			else
				if not (rec.overlay and rec.overlay.Parent) then
					buildOverlay(inst, rec)
					if not selected[rec.kind] then
						restoreRec(inst, rec) -- reset while the overlay was being built
						return
					end
					entry = getImage(rec.kind, selected[rec.kind])
				end
				if rec.overlay and rec.overlay.Parent then
					if entry.tintOnly then
						applyTint(inst, rec, entry.colour or colour)
					else
						rec.overlay.TextureContent = entry.content
					end
				end
			end
		end)
		if not ok then
			if inst:IsDescendantOf(game) and not unloaded then
				log("Apply error: " .. tostring(err))
			else
				untrack(inst)
			end
		end
	until not rec.dirty or unloaded or tracked[inst] ~= rec
	rec.busy = false
end

local function trackInstance(inst)
	if unloaded or tracked[inst] then
		return
	end
	if not (inst:IsA("SpecialMesh") or inst:IsA("MeshPart")) then
		return
	end
	local kind = KIND_BY_TEXTURE[numericId(readTextureId(inst)) or ""]
	if not kind then
		return
	end
	local isMeshPart = inst:IsA("MeshPart")
	local rec = { kind = kind, isMeshPart = isMeshPart, conns = {} }
	tracked[inst] = rec
	if isMeshPart then
		rec.original = inst.TextureContent
		local function onChange()
			task.spawn(applyTo, inst)
		end
		rec.conns[#rec.conns + 1] = inst:GetPropertyChangedSignal("TextureContent"):Connect(onChange)
		rec.conns[#rec.conns + 1] = inst:GetPropertyChangedSignal("TextureID"):Connect(onChange)
	end
	rec.conns[#rec.conns + 1] = inst.AncestryChanged:Connect(function()
		if not inst:IsDescendantOf(game) then
			untrack(inst)
		end
	end)
	rec.conns[#rec.conns + 1] = inst.Destroying:Connect(function()
		untrack(inst)
	end)
	task.spawn(applyTo, inst)
end

local function applyKind(kind)
	for inst, rec in pairs(tracked) do
		if rec.kind == kind then
			task.spawn(applyTo, inst)
		end
	end
end

-- a replaced custom-colour image is destroyed shortly after (unless it was selected again meanwhile)
local function retireCustom(kind, prev, colour)
	if prev and prev.custom and not (colour and prev.name == colour.name) then
		task.delay(RETIRE_DELAY, function()
			local key = kind .. ":" .. prev.name
			local entry = cache[key]
			local cur = selected[kind]
			if entry and not (cur and cur.name == prev.name) then
				cache[key] = nil
				if entry.image then
					pcall(function()
						entry.image:Destroy()
					end)
				end
			end
		end)
	end
end

-- selects a colour for one bomb type
local function selectColour(kind, colour)
	local prev = selected[kind]
	selected[kind] = colour
	applyKind(kind)
	retireCustom(kind, prev, colour)
end

local function applyHex(kind, text)
	local r, g, b = parseHex(text)
	if not r then
		return false
	end
	selectColour(kind, makeCustom(r, g, b))
	return true
end

-- back to the original bomb for one tab
local function resetKind(kind)
	local prev = selected[kind]
	selected[kind] = nil
	for inst, rec in pairs(tracked) do
		if rec.kind == kind then
			restoreRec(inst, rec)
		end
	end
	retireCustom(kind, prev, nil)
end

---------------------------------------------------------------------
-- GUI
---------------------------------------------------------------------
local function create(class, props, parent)
	local o = Instance.new(class)
	for k, v in pairs(props) do
		o[k] = v
	end
	o.Parent = parent
	return o
end

local guiParent
do
	local ok, h = pcall(function()
		return gethui and gethui()
	end)
	guiParent = (ok and h) or game:GetService("CoreGui")
end

local gui = create("ScreenGui", {
	Name = "BombRecolor_" .. tostring(math.random(1000, 9999)),
	ResetOnSpawn = false,
	ZIndexBehavior = Enum.ZIndexBehavior.Sibling,
	DisplayOrder = 50,
}, guiParent)

local main = create("Frame", {
	Size = UDim2.fromOffset(260, 460),
	Position = UDim2.new(0.5, -130, 0.5, -230),
	BackgroundColor3 = Color3.fromRGB(0, 0, 0),
	BorderSizePixel = 0,
	Active = true,
}, gui)
create("UICorner", { CornerRadius = UDim.new(0, 14) }, main)
create("UIStroke", { Color = Color3.fromRGB(60, 60, 75), Thickness = 1.5 }, main)

-- floating white star dots behind everything else in the window
local starLayer = create("Frame", {
	Name = "Stars",
	Size = UDim2.fromScale(1, 1),
	BackgroundTransparency = 1,
	BorderSizePixel = 0,
	ClipsDescendants = true,
	ZIndex = 0,
}, main)
local rng = Random.new()
local stars = {}
for i = 1, STAR_COUNT do
	local size = rng:NextInteger(2, 3)
	local dot = create("Frame", {
		Size = UDim2.fromOffset(size, size),
		BackgroundColor3 = Color3.fromRGB(255, 255, 255),
		BorderSizePixel = 0,
	}, starLayer)
	create("UICorner", { CornerRadius = UDim.new(1, 0) }, dot)
	stars[i] = {
		dot = dot,
		x = rng:NextNumber(),
		y = rng:NextNumber(),
		vx = rng:NextNumber(-0.012, 0.012),
		vy = rng:NextNumber(-0.03, -0.008),
		phase = rng:NextNumber(0, 6.28),
		rate = rng:NextNumber(0.6, 2),
	}
end
local starTime = 0
connect(RunService.Heartbeat, function(dt)
	if hidden or minimised then
		return
	end
	starTime += dt
	for _, s in ipairs(stars) do
		s.x = (s.x + s.vx * dt) % 1
		s.y = (s.y + s.vy * dt) % 1
		s.dot.Position = UDim2.fromScale(s.x, s.y)
		s.dot.BackgroundTransparency = 0.2 + 0.6 * (0.5 + 0.5 * math.sin(starTime * s.rate + s.phase))
	end
end)

local titleBar = create("Frame", { Size = UDim2.new(1, 0, 0, 42), BackgroundTransparency = 1 }, main)
create("TextLabel", {
	Size = UDim2.new(1, -100, 1, 0),
	Position = UDim2.fromOffset(16, 0),
	BackgroundTransparency = 1,
	Text = "BOMB RECOLOR",
	Font = Enum.Font.FredokaOne,
	TextSize = 18,
	TextColor3 = Color3.fromRGB(245, 245, 250),
	TextXAlignment = Enum.TextXAlignment.Left,
}, titleBar)

local function titleButton(text, xOffset)
	local b = create("TextButton", {
		Size = UDim2.fromOffset(30, 30),
		Position = UDim2.new(1, xOffset, 0, 6),
		BackgroundColor3 = Color3.fromRGB(34, 34, 44),
		Text = text,
		Font = Enum.Font.FredokaOne,
		TextSize = 18,
		TextColor3 = Color3.fromRGB(230, 230, 240),
		AutoButtonColor = true,
		BorderSizePixel = 0,
	}, titleBar)
	create("UICorner", { CornerRadius = UDim.new(0, 8) }, b)
	return b
end
local closeBtn = titleButton("X", -40)
local minBtn = titleButton("-", -76)

-- minimised bubble: white "V" on a black circle
local bubble = create("TextButton", {
	Size = UDim2.fromOffset(56, 56),
	Position = main.Position,
	BackgroundColor3 = Color3.fromRGB(0, 0, 0),
	Text = "V",
	Font = Enum.Font.FredokaOne,
	TextSize = 32,
	TextColor3 = Color3.fromRGB(255, 255, 255),
	AutoButtonColor = false,
	BorderSizePixel = 0,
	Visible = false,
}, gui)
create("UICorner", { CornerRadius = UDim.new(1, 0) }, bubble)
create("UIStroke", {
	ApplyStrokeMode = Enum.ApplyStrokeMode.Border,
	Color = Color3.fromRGB(70, 70, 80),
	Thickness = 1.5,
}, bubble)

local function applyVisibility()
	main.Visible = not hidden and not minimised
	bubble.Visible = not hidden and minimised
end

local function setMinimised(value)
	minimised = value
	if value then
		bubble.Position = UDim2.new(
			main.Position.X.Scale,
			main.Position.X.Offset,
			main.Position.Y.Scale,
			main.Position.Y.Offset
		)
	end
	applyVisibility()
end

-- dragging (onClick fires only when the press did not turn into a drag)
local function makeDraggable(handle, target, onClick)
	local dragging, moved, dragStart, startPos = false, false, nil, nil
	connect(handle.InputBegan, function(input)
		if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
			dragging, moved, dragStart, startPos = true, false, input.Position, target.Position
			local c
			c = input.Changed:Connect(function()
				if input.UserInputState == Enum.UserInputState.End then
					dragging = false
					c:Disconnect()
					if onClick and not moved then
						onClick()
					end
				end
			end)
		end
	end)
	connect(UserInputService.InputChanged, function(input)
		if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
			local d = input.Position - dragStart
			if d.Magnitude > DRAG_THRESHOLD then
				moved = true
			end
			if moved or not onClick then
				target.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
			end
		end
	end)
end
makeDraggable(titleBar, main)
makeDraggable(bubble, bubble, function()
	main.Position = UDim2.new(
		bubble.Position.X.Scale,
		bubble.Position.X.Offset,
		bubble.Position.Y.Scale,
		bubble.Position.Y.Offset
	)
	setMinimised(false)
end)

-- tabs
local tabButtons = {}
for i, kind in ipairs(KIND_ORDER) do
	local b = create("TextButton", {
		Size = UDim2.fromOffset(117, 34),
		Position = UDim2.fromOffset(10 + (i - 1) * 123, 48),
		Text = KINDS[kind].title,
		Font = Enum.Font.FredokaOne,
		TextSize = 14,
		AutoButtonColor = false,
		BorderSizePixel = 0,
	}, main)
	create("UICorner", { CornerRadius = UDim.new(0, 10) }, b)
	tabButtons[kind] = b
end

-- swatches (4 per row; the Gold swatch only shows on the prank bomb tab)
local grid = create("Frame", {
	Size = UDim2.fromOffset(240, 184),
	Position = UDim2.fromOffset(10, 90),
	BackgroundTransparency = 1,
}, main)
create("UIGridLayout", {
	CellSize = UDim2.fromOffset(74, 40),
	CellPadding = UDim2.fromOffset(9, 8),
	SortOrder = Enum.SortOrder.LayoutOrder,
}, grid)

local syncPicker -- defined with the hue box below, called by the swatch handlers

local swatches = {}
for i, colour in ipairs(COLOURS) do
	local c3 = Color3.fromRGB(colour.base[1], colour.base[2], colour.base[3])
	local lumv = 0.299 * c3.R + 0.587 * c3.G + 0.114 * c3.B
	local b = create("TextButton", {
		LayoutOrder = i,
		BackgroundColor3 = c3,
		Text = colour.rainbow and "" or colour.name:upper(),
		Font = Enum.Font.FredokaOne,
		TextSize = 13,
		TextColor3 = lumv > 0.55 and Color3.fromRGB(10, 10, 14) or Color3.fromRGB(250, 250, 255),
		AutoButtonColor = false,
		BorderSizePixel = 0,
	}, grid)
	create("UICorner", { CornerRadius = UDim.new(0, 10) }, b)
	if colour.rainbow then
		-- the gradient sits on its own frame so it does not tint the label
		b.BackgroundTransparency = 1
		local fill = create("Frame", {
			Size = UDim2.fromScale(1, 1),
			BackgroundColor3 = Color3.fromRGB(255, 255, 255),
			BorderSizePixel = 0,
			ZIndex = 1,
		}, b)
		create("UICorner", { CornerRadius = UDim.new(0, 10) }, fill)
		create("UIGradient", { Color = spectrum(RAINBOW_SAT, RAINBOW_VAL) }, fill)
		create("TextLabel", {
			Size = UDim2.fromScale(1, 1),
			BackgroundTransparency = 1,
			Text = "RAINBOW",
			Font = Enum.Font.FredokaOne,
			TextSize = 13,
			TextColor3 = Color3.fromRGB(255, 255, 255),
			TextStrokeTransparency = 0.4,
			TextStrokeColor3 = Color3.fromRGB(0, 0, 0),
			ZIndex = 2,
		}, b)
	end
	local stroke = create("UIStroke", {
		ApplyStrokeMode = Enum.ApplyStrokeMode.Border,
		Color = Color3.fromRGB(50, 50, 62),
		Thickness = 1,
	}, b)
	swatches[colour.name] = { button = b, stroke = stroke, colour = colour }
	connect(b.MouseButton1Click, function()
		selectColour(activeKind, colour)
		syncPicker()
		refreshUI()
	end)
end

---------------------------------------------------------------------
-- Hue box: saturation/value square + hue slider (applies when the drag is released)
---------------------------------------------------------------------
local svFrame = create("Frame", {
	Size = UDim2.fromOffset(240, 90),
	Position = UDim2.fromOffset(10, 284),
	BackgroundColor3 = Color3.fromRGB(255, 0, 0),
	BorderSizePixel = 0,
	Active = true,
}, main)
create("UICorner", { CornerRadius = UDim.new(0, 8) }, svFrame)
create("UIStroke", { Color = Color3.fromRGB(60, 60, 75), Thickness = 1 }, svFrame)

-- white -> transparent, left to right (saturation)
local satLayer = create("Frame", {
	Size = UDim2.fromScale(1, 1),
	BackgroundColor3 = Color3.fromRGB(255, 255, 255),
	BorderSizePixel = 0,
	ZIndex = 1,
}, svFrame)
create("UICorner", { CornerRadius = UDim.new(0, 8) }, satLayer)
create("UIGradient", {
	Transparency = NumberSequence.new({
		NumberSequenceKeypoint.new(0, 0),
		NumberSequenceKeypoint.new(1, 1),
	}),
}, satLayer)

-- transparent -> black, top to bottom (value)
local valLayer = create("Frame", {
	Size = UDim2.fromScale(1, 1),
	BackgroundColor3 = Color3.fromRGB(0, 0, 0),
	BorderSizePixel = 0,
	ZIndex = 2,
}, svFrame)
create("UICorner", { CornerRadius = UDim.new(0, 8) }, valLayer)
create("UIGradient", {
	Rotation = 90,
	Transparency = NumberSequence.new({
		NumberSequenceKeypoint.new(0, 1),
		NumberSequenceKeypoint.new(1, 0),
	}),
}, valLayer)

local svCursor = create("Frame", {
	Size = UDim2.fromOffset(14, 14),
	BackgroundColor3 = Color3.fromRGB(255, 255, 255),
	BorderSizePixel = 0,
	ZIndex = 3,
	AnchorPoint = Vector2.new(0.5, 0.5),
}, svFrame)
create("UICorner", { CornerRadius = UDim.new(1, 0) }, svCursor)
create("UIStroke", { Color = Color3.fromRGB(0, 0, 0), Thickness = 2 }, svCursor)

-- hue slider: red, yellow, green, cyan, blue, purple/pink, back to red
local hueBar = create("Frame", {
	Size = UDim2.fromOffset(204, 22),
	Position = UDim2.fromOffset(10, 384),
	BackgroundColor3 = Color3.fromRGB(255, 255, 255),
	BorderSizePixel = 0,
	Active = true,
}, main)
create("UICorner", { CornerRadius = UDim.new(0, 8) }, hueBar)
create("UIStroke", { Color = Color3.fromRGB(60, 60, 75), Thickness = 1 }, hueBar)
create("UIGradient", { Color = spectrum(1, 1) }, hueBar)

local hueCursor = create("Frame", {
	Size = UDim2.new(0, 6, 1, 6),
	Position = UDim2.new(0, 0, 0.5, 0),
	AnchorPoint = Vector2.new(0.5, 0.5),
	BackgroundColor3 = Color3.fromRGB(255, 255, 255),
	BorderSizePixel = 0,
	ZIndex = 2,
}, hueBar)
create("UICorner", { CornerRadius = UDim.new(0, 3) }, hueCursor)
create("UIStroke", { Color = Color3.fromRGB(0, 0, 0), Thickness = 1.5 }, hueCursor)

local previewChip = create("Frame", {
	Size = UDim2.fromOffset(28, 22),
	Position = UDim2.fromOffset(222, 384),
	BackgroundColor3 = Color3.fromRGB(255, 0, 0),
	BorderSizePixel = 0,
}, main)
create("UICorner", { CornerRadius = UDim.new(0, 6) }, previewChip)
create("UIStroke", { Color = Color3.fromRGB(80, 80, 95), Thickness = 1.5 }, previewChip)

local resetBtn = create("TextButton", {
	Size = UDim2.fromOffset(240, 30),
	Position = UDim2.fromOffset(10, 416),
	BackgroundColor3 = Color3.fromRGB(28, 28, 36),
	Text = "RESET TO DEFAULT",
	Font = Enum.Font.FredokaOne,
	TextSize = 14,
	TextColor3 = Color3.fromRGB(235, 235, 245),
	AutoButtonColor = true,
	BorderSizePixel = 0,
}, main)
create("UICorner", { CornerRadius = UDim.new(0, 10) }, resetBtn)
create("UIStroke", {
	ApplyStrokeMode = Enum.ApplyStrokeMode.Border,
	Color = Color3.fromRGB(60, 60, 75),
	Thickness = 1,
}, resetBtn)

local function updatePickerVisuals()
	local r, g, b = hsvToRgb(pickerHue, 1, 1)
	svFrame.BackgroundColor3 = Color3.fromRGB(r, g, b)
	local pr, pg, pb = hsvToRgb(pickerHue, pickerSat, pickerVal)
	previewChip.BackgroundColor3 = Color3.fromRGB(pr, pg, pb)
	svCursor.Position = UDim2.fromScale(pickerSat, 1 - pickerVal)
	hueCursor.Position = UDim2.new(pickerHue, 0, 0.5, 0)
end

-- show the selected colour in the hue box (Rainbow has no fixed colour, so the box stays where it was)
syncPicker = function()
	local cur = selected[activeKind]
	if cur and cur.base and not cur.rainbow then
		pickerHue, pickerSat, pickerVal = rgbToHsv(cur.base[1], cur.base[2], cur.base[3])
	end
	updatePickerVisuals()
end

local function applyPickerColour()
	local r, g, b = hsvToRgb(pickerHue, pickerSat, pickerVal)
	selectColour(activeKind, makeCustom(r, g, b))
	refreshUI()
end

local function isPress(input)
	return input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch
end

-- Input positions and AbsolutePosition can differ by the top-bar inset depending on where the executor parents the GUI.
-- A press that reached the frame proves the cursor is inside it, so the offset is re-measured on every press.
local inputOffset = Vector2.zero
local function calibrate(frame, pos)
	local ap, sz = frame.AbsolutePosition, frame.AbsoluteSize
	local inset = GuiService:GetGuiInset()
	local candidates = { Vector2.zero, Vector2.new(0, inset.Y), Vector2.new(0, -inset.Y), inset, -inset }
	for _, off in ipairs(candidates) do
		local x, y = pos.X + off.X, pos.Y + off.Y
		if x >= ap.X - 2 and x <= ap.X + sz.X + 2 and y >= ap.Y - 2 and y <= ap.Y + sz.Y + 2 then
			inputOffset = off
			return
		end
	end
	inputOffset = Vector2.zero
end

local function fractionIn(frame, pos)
	local ap, sz = frame.AbsolutePosition, frame.AbsoluteSize
	return math.clamp((pos.X + inputOffset.X - ap.X) / math.max(sz.X, 1), 0, 1),
		math.clamp((pos.Y + inputOffset.Y - ap.Y) / math.max(sz.Y, 1), 0, 1)
end

local function handleSV(pos)
	local fx, fy = fractionIn(svFrame, pos)
	pickerSat, pickerVal = fx, 1 - fy
	updatePickerVisuals()
end

local function handleHue(pos)
	local fx = fractionIn(hueBar, pos)
	pickerHue = fx
	-- on white/grey/black the hue would be invisible, so lift saturation/brightness until the slider shows a colour
	if pickerSat < 0.35 then
		pickerSat = 0.9
	end
	if pickerVal < 0.35 then
		pickerVal = 0.9
	end
	updatePickerVisuals()
end

local lastLiveApply = 0
local function liveApply()
	if LIVE_APPLY_INTERVAL > 0 and os.clock() - lastLiveApply >= LIVE_APPLY_INTERVAL then
		lastLiveApply = os.clock()
		applyPickerColour()
	end
end

local pickerDrag = nil -- "sv" | "hue" while a press is held on the hue box
connect(svFrame.InputBegan, function(input)
	if isPress(input) then
		calibrate(svFrame, input.Position)
		pickerDrag = "sv"
		handleSV(input.Position)
	end
end)
connect(hueBar.InputBegan, function(input)
	if isPress(input) then
		calibrate(hueBar, input.Position)
		pickerDrag = "hue"
		handleHue(input.Position)
	end
end)
connect(UserInputService.InputChanged, function(input)
	if not pickerDrag then
		return
	end
	if input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch then
		if pickerDrag == "sv" then
			handleSV(input.Position)
		else
			handleHue(input.Position)
		end
		liveApply()
	end
end)
connect(UserInputService.InputEnded, function(input)
	if pickerDrag and isPress(input) then
		pickerDrag = nil
		applyPickerColour() -- final colour on release
	end
end)

refreshUI = function()
	if unloaded then
		return
	end
	for kind, b in pairs(tabButtons) do
		local on = kind == activeKind
		b.BackgroundColor3 = on and Color3.fromRGB(236, 236, 242) or Color3.fromRGB(28, 28, 36)
		b.TextColor3 = on and Color3.fromRGB(12, 12, 16) or Color3.fromRGB(150, 150, 165)
	end
	local cur = selected[activeKind]
	for name, s in pairs(swatches) do
		s.button.Visible = colourAvailable(activeKind, s.colour)
		local on = cur and not cur.custom and cur.name == name
		s.stroke.Color = on and Color3.fromRGB(255, 255, 255) or Color3.fromRGB(50, 50, 62)
		s.stroke.Thickness = on and 3 or 1
	end
end

for kind, b in pairs(tabButtons) do
	connect(b.MouseButton1Click, function()
		activeKind = kind
		syncPicker()
		refreshUI()
	end)
end

connect(resetBtn.MouseButton1Click, function()
	resetKind(activeKind)
	refreshUI()
end)

connect(minBtn.MouseButton1Click, function()
	setMinimised(true)
end)

connect(UserInputService.InputBegan, function(input, processed)
	if not processed and input.KeyCode == TOGGLE_KEY then
		hidden = not hidden
		applyVisibility()
	end
end)

---------------------------------------------------------------------
-- Unload (restores every original bomb)
---------------------------------------------------------------------
local function unload()
	if unloaded then
		return
	end
	unloaded = true
	for _, c in ipairs(conns) do
		c:Disconnect()
	end
	for inst, rec in pairs(tracked) do
		for _, c in ipairs(rec.conns) do
			c:Disconnect()
		end
		pcall(function()
			if rec.isMeshPart then
				if rec.original then
					inst.TextureContent = rec.original
				end
				if rec.origColor then
					inst.Color = rec.origColor
				end
			else
				if rec.overlay then
					rec.overlay:Destroy()
				end
				if rec.origScale then
					inst.Scale = rec.origScale
				end
				if rec.origColor and inst.Parent and inst.Parent:IsA("BasePart") then
					inst.Parent.Color = rec.origColor
				end
			end
		end)
	end
	table.clear(tracked)
	for _, entry in pairs(cache) do
		if entry.image then
			pcall(function()
				entry.image:Destroy()
			end)
		end
	end
	table.clear(cache)
	for _, template in pairs(meshTemplates) do
		pcall(function()
			template:Destroy()
		end)
	end
	table.clear(meshTemplates)
	pcall(function()
		gui:Destroy()
	end)
	if ENV.__MMV_BombRecolor and ENV.__MMV_BombRecolor.Unload == unload then
		ENV.__MMV_BombRecolor = nil
	end
end
connect(closeBtn.MouseButton1Click, unload)

ENV.__MMV_BombRecolor = {
	Unload = unload,
	Reset = function(kind) -- debug helper: back to the original bomb for "Gold" or "Fake"
		resetKind(kind)
		refreshUI()
	end,
	Select = function(kind, name) -- debug helper: a colour name, or a hex string
		if name:sub(1, 1) == "#" then
			local ok = applyHex(kind, name)
			refreshUI()
			return ok
		end
		for _, c in ipairs(COLOURS) do
			if c.name == name and colourAvailable(kind, c) then
				selectColour(kind, c)
				refreshUI()
				return true
			end
		end
		return false
	end,
	Tracked = function()
		local t = {}
		for inst, rec in pairs(tracked) do
			t[#t + 1] = rec.kind .. " " .. inst:GetFullName() .. (rec.overlay and " [overlay]" or "")
		end
		return t
	end,
}

---------------------------------------------------------------------
-- Start: watch for bombs, decode both textures at once, prepare every colour in the background
---------------------------------------------------------------------
connect(workspace.DescendantAdded, trackInstance)
connect(Players.DescendantAdded, trackInstance)

-- both decodes start immediately and in parallel
for _, kind in ipairs(KIND_ORDER) do
	task.spawn(function()
		local ok, err = pcall(loadSource, kind)
		if not ok then
			log("texture load failed: " .. tostring(err))
		end
	end)
end

-- find bombs that already exist (time-sliced, Players first because bombs usually sit in tools)
task.spawn(function()
	local t0 = os.clock()
	local n = 0
	for _, root in ipairs({ Players, workspace }) do
		for _, d in ipairs(root:GetDescendants()) do
			if unloaded then
				return
			end
			trackInstance(d)
			n += 1
			if n % 256 == 0 and os.clock() - t0 > SLICE_BUDGET then
				task.wait()
				t0 = os.clock()
			end
		end
	end
end)

-- pre-build every colour so a click is just a texture swap; a click on a colour that is not built yet builds it on the spot
task.spawn(function()
	local t0 = os.clock()
	for _, kind in ipairs(KIND_ORDER) do
		for _, colour in ipairs(COLOURS) do
			if colourAvailable(kind, colour) then
				if unloaded then
					return
				end
				local ok, err = pcall(getImage, kind, colour)
				if not ok then
					log("texture prep failed: " .. tostring(err))
					return
				end
				if os.clock() - t0 > SLICE_BUDGET then
					task.wait()
					t0 = os.clock()
				end
			end
		end
	end
	log("ready")
end)

updatePickerVisuals()
refreshUI()
