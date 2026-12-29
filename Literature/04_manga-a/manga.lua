-- Read the Markdown appendix as data. Never execute the author's text as TeX.
local M, lines, panel = {}, {}, 0
local active = false
for line in io.lines("main.tex") do
  if active then
    if line:match("^##%s+") then
      panel = panel + 1
    elseif line:match("^#%s+") then
      M.title = line:sub(3)
    elseif panel > 0 then
      local words = line:match("「(.-)」")
      if words then lines[panel] = (lines[panel] or "") .. words end
    end
  elseif line == "% KuriTexManga: Markdown" then active = true end
end
if panel ~= 4 then tex.error("Please use four Markdown panels (##)") end
function M.say(i,x,y)
  local s = lines[i] or ""
  local n = utf8.len(s)
  if n == 0 then return end
  if n > 18 then tex.error("Panel "..i.." exceeds 18 characters") end
  local cols = math.ceil(n/6)
  local rows = math.ceil(n/cols)
  local function command(fmt, ...) tex.sprint(string.format(fmt,...)) end
  command("\\draw[fill=white,line width=.8pt] (%g,%g) ellipse (%gmm and %gmm);",x,y,6+cols*3,5+rows*2.2)
  local k = 0
  for _,cp in utf8.codes(s) do
    local col = math.floor(k/rows)
    local row = k%rows
    local size = math.min(rows,n-col*rows)
    if k>=rows and cp==0x3002 and row==0 then col,row,size=col-1,rows-1,rows; x=x+0.5; y=y-3.8 end
    local dx,dy = 0,0
    if cp==0x3002 or cp==0x3001 then dx,dy=2,2 end
    command("\\node[inner sep=0pt,font=\\speechfont] at (%g,%g) {",x+((cols-1)/2-col)*5.6+dx,y+((size-1)/2-row)*4.35+dy)
    tex.sprint(-2,utf8.char(cp))
    tex.sprint("};")
    k=k+1
  end
end
return M
