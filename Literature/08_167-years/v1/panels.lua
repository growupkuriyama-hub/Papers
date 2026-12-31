-- Coordinates in a 794 x 1120 facsimile. Shared edges follow the original gutters.
local cuts={
 {{12,12,783,392,12,12,783,12,783,392,422,390,12,382}, {422,389,783,716,422,390,783,392,783,716,414,713},{12,382,422,713,12,382,422,390,414,713,12,703},{414,713,783,990,414,713,783,716,783,994,406,986},{12,703,414,986,12,703,414,713,406,986,12,986}},
 {{10,10,794,367,10,10,794,10,794,370,10,364},{369,367,794,701,369,367,794,370,794,703,365,693},{10,364,369,693,10,364,369,367,365,693,10,688},{399,694,794,1050,399,694,794,703,794,1050,393,1050},{10,688,399,1050,10,688,399,694,393,1050,10,1050}},
 {{385,10,794,360},{10,10,385,360},{10,360,794,601,10,360,794,360,794,601,10,600},{10,600,794,870,10,600,794,601,794,870,731,870,731,818,10,815},{10,815,794,1075,10,815,731,818,731,870,794,870,794,1075,10,1075}}
}
local sx,sy=515.76/794,728.4/1120
local function emit(fmt,...) tex.sprint(string.format(fmt,...)) end
local function layer(p,b,x,y)
 local l,t,r,d=table.unpack(b,1,4)
 if #b==4 then b={l,t,r,d,l,t,r,t,r,d,l,d} end
 local a={}
 for k=5,#b,2 do a[#a+1]=string.format("%.4f %.4f %s",b[k]*sx,(1120-b[k+1])*sy,k==5 and "m" or "l") end
 emit("\\layer{%.4f}{%.4f}{%s h}{%d}",x*sx,-y*sy,table.concat(a," "),p)
end
local pos,lines,edits={},{},{}
local regions={
 {"1.3",117,430,71,136,"私が死んで千年後にもし目覚めたらまずリーマン予想はとけたのかと聞くだろう。"},
 {"1.4",425,741,50,140,"私はリーマン予想を解いた"},
 {"2.2",497,408,78,85,"ゼータ関数っていうのが現代数学の中心テーマなんだ"},
 {"2.2",386,431,70,80,"それは物理学に応用できそうだな…"},
 {"3.5",743,890,36,85,"話をまとめよう。"},
 {"3.5",503,831,215,191,"人類の精神は長く孤独だった・・・が、来たる2027年、AIというフレネミーなのか本当の親友なのかよくわからない存在が人類の孤独を終わらせるのかもしれません。"},
 }
function readScript()
 local id
 for line in io.lines("main.tex") do
  local key,x,y=line:match("^%- (%d%.%d) ([%-%d.]+) ([%-%d.]+)")
  if key then id=key pos[id]={tonumber(x),tonumber(y)} lines[id]={} end
  if line:match("^> ") then table.insert(lines[id],line:sub(3)) end
 end
 local count={}
 for _,r in ipairs(regions) do
  local k=r[1]
  count[k]=(count[k] or 0)+1
  local v=assert(lines[k][count[k]],"Missing quote in "..k)
  if v~=r[6] then
   if not next(edits) then tex.sprint("\\usepackage{luatexja}") end
   r[7]=v
   table.insert(edits,r)
  end
 end
end
-- Vertical columns. The original lettering stays visible until a quote changes.
local function replacements(key,_,dx,dy)
 for _,r in ipairs(edits) do
  if r[1]==key then
   local _,x,y,w,h,_,v=table.unpack(r)
   local size=math.min(18,w,h)
   while math.floor(w/size)*math.floor(h/size)<utf8.len(v) do size=size*.96 end
   local n=math.floor(h/size)
   emit("\\lettering{%.3f}{%.3f}{%.3f}{%.3f}{}",(dx+x)*sx,(1120-y-dy-h)*sy,w*sx,h*sy)
   local i=0
   for _,c in utf8.codes(v) do
    local a=(dx+x+w-size*(1+math.floor(i/n)))*sx
    local b=(1120-y-dy-size*(i%n+.84))*sy
    emit("\\put(%.3f,%.3f){\\fontsize{%.3fbp}{%.3fbp}\\selectfont ",a,b,size*sx*.93,size*sy)
    tex.sprint(-2,utf8.char(c))
    tex.sprint("}")
    i=i+1
   end
  end
 end
end
function render()
 for p,row in ipairs(cuts) do
  tex.sprint("\\noindent\\begin{picture}(0,728.4)")
  for i,b in ipairs(row) do
   local key=p.."."..i
   local x,y=table.unpack((assert(pos[key],key)))
   layer(p,b,x,y)
   replacements(key,lines[key],x,y)
  end
  if p==1 then layer(p,{12,986,406,1018,12,986,406,986,783,994,783,1020,12,1020},0,0) end
  layer(p,{620,1075,735,1118},0,0)
  tex.sprint("\\end{picture}\\par\\newpage")
 end
end
