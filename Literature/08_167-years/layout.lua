local pages,p={},0
for s in io.lines("main.tex") do
 if s:match("^## ") then p=p+1 pages[p]={} end
 local k,v=s:match("^%- (%w+) (.+)")
 if k then pages[p][k]=v end
end
local function out(s,...) tex.sprint(string.format(s,...)) end
local ink="0.08 0.075 0.07"
local red="0.14 0.14 0.14"
local fonts={}
local function face(b,size)
 local key=b..size
 if not fonts[key] then
  local n="Kuripage"..b
  local sz=math.floor(size*65781.76)
  local f={name=n,fullname=n,psname=n,filename=n..".ttf",size=sz,designsize=sz,format="truetype",type="real",embedding="subset",encodingbytes=2,characters={},parameters={space=sz/4,quad=sz}}
  for c,a in pairs(dofile(n..".lua")) do
   f.characters[c]={index=a[1],width=math.floor(a[2]*sz/1000),height=math.floor(sz*.88),depth=math.floor(sz*.12),tounicode=string.format("%04X",c)}
  end
  fonts[key]={font.define(f),f}
 end
 return table.unpack(fonts[key])
end
local function raw(s) out("\\put(0,0){\\pdfextension literal {q %s Q}}",s) end
local function line(x,y,u,v,w,c) raw(string.format("%s RG %f w %f %f m %f %f l S",c or ink,w or 1,x,594-y,u,594-v)) end
local function box(x,y,w,h,c) raw(string.format("%s %f %f %f %f re %s",c and c.." rg" or ink.." RG 1.5 w",x,594-y-h,w,h,c and "f" or "S")) end
local function txt(s,x,y,z,w,b,c,leading)
 for v in s:gmatch("[^|]+") do
  local id,f=face(b and "Sans" or "Serif",z)
  local width,extra=0,false
  for _,ch in utf8.codes(v) do
   if not f.characters[ch] then extra=true end
   width=width+(f.characters[ch] and f.characters[ch].width/65781.76 or z)
  end
  if width>w then
   if width>w*1.12 then texio.write_nl("FIT "..v.." "..math.floor(z*w/width*10)/10) end
   id=face(b and "Sans" or "Serif",z*w/width)
  end
  out("\\put(%f,%f){\\pdfextension literal direct {%s rg}\\hbox{\\directlua{font.current(%d)}",x,594-y,c or ink,id)
  if extra then
   out('\\font\\more="[HaranoAji%s.otf]:mode=node" at %.5fbp\\more ',b and "Gothic-Bold" or "Mincho-Regular",z*math.min(1,w/width))
  end
  tex.sprint(-2,v)
  tex.sprint("}\\pdfextension literal direct {0 g}}")
  y=y+(leading or z*1.52)
 end
end
local function t(k,...) txt(assert(pages[p][k],k),...) end
-- Clip only the ink required for each illustration. Coordinates follow the scan.
local function art(n,x,y,w,a,b,r,d,path)
 local scale=w/(r-a)
 local u,v=x-a*scale,594-y-(1120-b)*scale
 local clip=""
 path=path or {a,b,r,b,r,d,a,d}
 for i=1,#path,2 do clip=clip..string.format("%.3f %.3f %s ",path[i]*scale,(1120-path[i+1])*scale,i==1 and "m" or "l") end
 out("\\art{%f}{%f}{%s h}{%d}{%f}",u,v,clip,n,794*scale)
end
-- Hand-drawn single-digit folios, in bp, centered below the page.
local folios={
 "4.1 12.9 m 4.8 8.2 5 7.6 5.1 4.3 c 5.2 2.5 5.4 1.2 5.1 .5 c",
 ".3 10.3 m -.4 14.2 5.4 13.4 8.2 11.3 c 11.6 8.8 7 3.1 2.7 1.7 c 4.4 .5 8.3 .9 10.7 .4 c",
 "-.5 11.6 m .1 14.9 10.3 13.5 9.4 9.8 c 9 7.7 8.3 6.6 2.1 7.2 c 6.3 7.3 10.4 6.2 10.3 3.1 c 10.2 .5 5.2 -.2 1.8 .7 c",
 "5.7 13.1 m 4.1 10.1 1.3 7.3 -.1 4.8 c 2.4 4.2 7.5 4.9 10.6 4.7 c 7.5 10.3 m 7.1 8.3 8.2 1.5 8 .2 c",
 "9.3 13.1 m 7.2 12.8 4.6 13.2 1.9 12.5 c 1.6 10.1 1.1 8.8 1.2 7.1 c 5.7 9.3 10.7 7 9.4 3.2 c 8.5 -.2 3.4 -.1 .3 1.5 c",
 "8.1 13 m 4.8 12.3 .1 7 .8 3.2 c 1.5 -.5 8.5 -.9 9.3 2.5 c 10.3 6.3 4.7 8.4 1.1 4.9 c",
 ".4 9.8 m .4 11.3 -.1 12 .1 12.9 c 3.2 12.5 7.4 13.2 10.1 12.6 c 7.4 9.1 4.3 4.5 4.3 .3 c"
}
local tilt={.02,-.052,.023,.065,-.012,.056,.034}
local function page(i)
 p=i
 tex.sprint("\\noindent\\begin{picture}(0,594)")
 raw(string.format("0 G 1 J 1 j 1.82 w .80 %f %f .78 206 11.5 cm %s S",tilt[i],-tilt[i],folios[i]))
end
local function finish() tex.sprint("\\end{picture}\\par\\newpage") end
-- Coordinates local to each balloon. Speech tails are part of the outline.
local voices={
 quote={10,423,104,137,10.2,
 "54 2 m 87 -1 101 20 101 64 c 101 72 100 80 99 85 c 122 82 l 98 94 l 93 123 77 136 53 135 c 22 137 5 118 4 80 c 1 39 11 5 54 2 c"},
 hugh={315,382,96,147,11.7,
 "50 2 m 78 2 93 30 92 74 c 91 117 74 146 48 145 c 20 145 8 117 6 88 c -16 84 l 5 77 l 3 40 16 3 50 2 c"},
 free={8,395,98,136,12,
 "45 3 m 74 0 91 20 93 57 c 114 77 l 94 66 l 94 103 78 132 49 133 c 16 135 5 104 4 72 c 2 37 17 7 45 3 c"},
 god={12,263,48,59,15,
 "21 5 m 27 0 39 5 39 12 c 48 14 49 25 44 30 c 50 38 44 48 37 48 c 35 58 24 59 19 54 c 9 57 2 49 5 41 c -1 36 1 25 6 22 c 2 13 12 3 21 5 c"},
 voice={341,24,67,133,13,
 "38 2 m 59 3 65 34 63 68 c 62 101 53 128 32 130 c 13 130 2 105 3 68 c 4 30 14 1 38 2 c"}
}
local function outline(x,y,path,w)
 raw(string.format("1 0 0 -1 %f %f cm 1 g 0 G 1 J 1 j %f w %s h B",x,594-y,w,path))
end
local originals={
{1,285,146,678,349,{285,146,676,146,676,347,285,347}},
{1,142,498,369,698,{142,695,185,648,214,611,203,577,211,510,267,498,313,511,306,622,306,647,343,661,367,698}},
{1,482,723,635,961,{485,805,531,791,555,803,586,723,632,723,634,962,481,962}},
{1,201,797,327,945},
{2,215,102,585,356,{215,166,268,166,272,151,337,147,349,160,351,200,355,237,369,267,379,271,391,263,406,258,425,264,439,248,446,156,448,101,581,101,577,357,225,352,227,261,215,236}},
{2,371,500,637,640,{371,527,386,533,407,539,447,540,468,512,479,502,526,516,549,512,590,495,634,501,638,636,371,636}},
{2,169,473,269,565},
{2,407,791,585,1012},
{2,171,769,325,1008},
{3,393,98,662,350,{393,98,523,98,523,146,537,149,537,193,546,210,563,222,563,237,661,237,661,350,393,350}},
{3,75,152,328,348,{75,152,226,152,226,240,259,261,265,295,328,300,328,348,75,348}},
{3,252,397,557,591},
{3,260,634,566,805,{260,650,374,634,393,692,455,693,566,742,536,805,262,805}},
{3,73,826,467,1032,{73,826,335,826,335,910,464,910,464,1032,73,1032}},
{3,175,1040,259,1069},
}
local function pic(i,x,y,w)
 local a=originals[i]
 art(a[1],x,y,w,table.unpack(a,2))
 if i==1 then box(x+w*.459,y+w*.078,w*.205,w*.19,"1 1 1") end
end
local white="1 1 1"
local function scene(i,x,y,w,h,offset)
 local a=i%2==1 and 26 or 527
 local b=({27,27,535,535,1030,1030})[i]
 local s=math.max(w/471,h/467)
 local u=x-a*s-(471*s-w)/2
 local v=594-y-(1536-b)*s+(467*s-h)*(offset or .5)
 out("\\scene{%f}{%f}{%f %f %f %f re}{%f}",u,v,x-u,594-y-h-v,w,h,1024*s)
end
-- Source rectangles in pixels, measured independently of output dimensions.
local sheets={
 aiFriends={1,1,{{0,0,1,1}}},
 morning={1254,1254,{{0,0,1254,1254}}},
 backdrops={1254,1254,{{14,14,614,614},{639,14,1240,614},{14,639,614,1240},{639,639,1240,1240}}},

 inserts={1024,1536,{{29,49,495,505},{523,49,989,505},{29,539,495,995},{523,539,989,995},{29,1028,495,1484},{523,1028,989,1484}}},
 finale={1254,1254,{{0,0,622,626},{631,0,1253,626},{0,630,622,1254},{631,630,1253,1254}}}
}
local function panel(sheet,i,x,y,w,h,bias)
 local atlas=sheets[sheet]
 local a,b,r,d=table.unpack(atlas[3][i])
 local s=math.max(w/(r-a),h/(d-b))
 local u=x-a*s-((r-a)*s-w)/2
 local v=594-y-(atlas[2]-b)*s+((d-b)*s-h)*(bias or .5)
 out("\\panelimage{%f}{%f}{%f %f %f %f re}{%f}{%s}",u,v,x-u,594-y-h-v,w,h,atlas[1]*s,sheet)
end
local function vertical(s,x,y,size,h,b,c,pitch)
 local col=0
 for v in s:gmatch("[^|]+") do
  local z=math.min(size,h/utf8.len(v))
  local u=x-col*(pitch or size*1.43)
  local j=0
  for _,ch in utf8.codes(v) do
   local a=utf8.char(ch)
   local q=y+j*z
   if a=="ー" then line(u+z*.5,q+1,u+z*.5,q+z*.9,b and 1.35 or .85,c)
   elseif a=="…" then for k=1,3 do box(u+z*.45,q+z*(k-.5)/3,z*.12,z*.12,c or ink) end
   else
    local dx,dy=0,0
    if a=="、" or a=="。" then dx,dy=z*.6,-z*.55
    elseif a=="「" then a="﹁"
    elseif a=="」" then a="﹂"
    elseif ("ぁぃぅぇぉゃゅょっァィゥェォャュョッ"):find(a,1,true) then dx,dy=z*.08,-z*.08 end
    txt(a,u+dx,q+.85*z+dy,z,z+.1,b,c)
   end
   j=j+1
  end
  col=col+1
 end
end
local function v(k,...) vertical(assert(pages[p][k],k),...) end
local function frame(x,y,w,h) box(x,y,w,h) end
local function black(x,y,w,h) box(x,y,w,h,"0 0 0") end
local function tag(s,x,y,w) black(x,y,w,19) txt(s,x+5,y+14,10,w-10,true,white) end
local function strip(s,x,y,w,h,z) box(x,y,w,h,white) frame(x,y,w,h) vertical(s,x+w-z-6,y+7,z,h-12) end
local function say(key)
 local x,y,w,h,z,path=table.unpack(voices[key])
 outline(x,y,path,1.38)
 if key=="god" then
  outline(x+40,y+50,"0 4 m -1 -1 8 -2 9 3 c 10 8 1 10 0 4 c",1.1)
  outline(x+52,y+59,"0 2 m 0 -1 5 -1 5 2 c 5 5 0 5 0 2 c",1)
 end
 local s=pages[p][key]
 if key=="hugh" then s=s:gsub("中心テーマ|なんだ。","中心|テーマなんだ。") end
 local cols={}
 for part in s:gmatch("[^|]+") do cols[#cols+1]=part end
 local pitch=z*1.32
 for j,part in ipairs(cols) do
  local mid=(#cols+1)/2-j
  local edge=math.abs(mid)
  local size=math.min(z,(h-26-10*edge)/utf8.len(part))
  local slack=h-size*utf8.len(part)
  local top=y+slack*.5
  if j==#cols and #cols>1 then top=top-math.max(0,slack-42)*.25 end
  vertical(part,x+w/2+mid*pitch-size/2,top,size,h,true)
 end
end
local function band(s,y,z)
 black(18,y,384,z+14) txt(s,27,y+z+4,z,366,true,white)
end
-- Preserve the artist's ink as independent clipped layers above the new backgrounds.
local function foreground(n,x,y,w,a,b,r,d,points)
 local ox,oy=130,140
 if n==3 then ox,oy=250,620 end
 for i=1,#points,2 do points[i]=points[i]+ox points[i+1]=points[i+1]+oy end
 art(n,x,y,w,a+ox,b+oy,r+ox,d+oy,points)
end
page(1)
if pages[1].title=="１６７年の孤独" and pages[1].series=="本当の仲間" then art(1,21,10,208,274,58,465,134,{274,58,465,58,465,132,274,132})
else t("series",20,30,12,180,true) t("title",20,71,28,215,true) end
if pages[1].author=="Leonald Kuriyama　2026. Nov." then
 tex.sprint("\\put(250,536){\\raisebox{0pt}[0pt][0pt]{\\resizebox{144bp}{!}{\\MeSignature}}}")
 art(1,297,62,82,482,116.6,577,135.2)
else
 t("author",267,67,9,131,true)
end
panel("backdrops",1,19,103,283,151,.94)
foreground(1,32,122,154,171,40,370,215,{
171,184,180,158,177,110,187,96,208,91,238,91,251,96,259,96,257,86,249,84,247,55,260,53,268,45,287,40,308,45,315,54,324,78,315,92,305,102,298,106,311,116,335,131,342,155,364,160,370,187,346,190,326,216,296,208,224,210,223,199,201,198})
foreground(1,209,212,85,418,156,543,207,{418,202,425,155,539,164,543,209})
frame(18,102,384,178)
tag(pages[p].year,19,103,78)
v("intro",374,114,13,150)
t("name",29,268,10,253,true)
t("aside",27,293,8.6,365)
band(pages[p].primes,302,13)
frame(18,336,384,82)
line(45,391,161,391) line(72,345,72,409) line(114,343,114,403,.7)
for _,y in ipairs({349,355,367,377,384}) do black(112,y,4,4) end
txt("Im",51,351,9,18,true) txt("½",109,405,10,15,true) txt("Re",147,405,9,17,true)
txt("非自明な零点の実部はすべて ½ か？",27,415,7.1,148,true)
t("zeta",181,355,11,215) t("note",180,406,7.2,215,true)
panel("backdrops",2,92,429,154,132)
foreground(1,104,434,141,9,358,238,564,{
9,558,29,514,41,501,92,471,91,443,78,439,74,426,81,415,85,390,95,371,111,361,133,358,153,362,168,376,177,405,175,429,171,464,158,482,159,492,177,510,216,521,238,563,9,563})
frame(18,428,384,134)
strip(pages[p].date,371,422,27,144,11)
t("hil",250,449,9.3,117)
say("quote")
t("david",252,516,8,115,true) t("student",252,528,8,115) t("tokyo",252,542,7.8,115)
finish()
page(2)
frame(200,39,202,165)
panel("backdrops",3,201,40,122,144)
foreground(1,208,78,109,336,669,495,822,{
337,804,377,740,415,734,411,714,416,692,433,678,450,676,463,688,478,697,480,721,469,733,487,754,495,815,467,821,343,821})
foreground(1,219,71,36,360,667,414,731,{360,712,365,685,377,674,397,667,409,676,409,703,415,718,406,716,397,729,375,731})
v("intro",382,49,11.5,133)
tag(pages[p].year,200,39,72)
t("name",205,198,8.5,189,true)
scene(4,18,39,174,165) frame(18,39,174,165)
strip(pages[p].sound,22,33,25,85,13)
band(pages[p].letter,211,21)
t("aside",24,260,9.2,365)
scene(1,234,269,168,150) frame(234,269,168,150)
scene(2,18,269,208,150,.27) frame(18,269,208,150)
say("god")
frame(18,428,384,121)
scene(3,19,429,155,119,.66)
v("setup",382,436,11.5,104,true)
v("joke",298,436,11.5,105,false,nil,17)
t("note",20,563,9.5,382,true)
finish()
page(3)
band(pages[p].intro,38,13)
panel("inserts",1,18,73,211,205)
frame(18,73,384,205)
v("machine",380,93,13.5,164,true,nil,26)
txt("真空管",244,134,10,51,true) line(241,130,178,112,1) line(178,112,185,111,1) line(178,112,184,117,1)
t("name",236,268,9,160,true)
t("parts",22,293,9.5,374)
t("enigma",22,307,9.5,374)
black(18,317,384,46)
t("aside",27,329,9,370,true,white,12.5)
t("year",21,379,10.8,380,true)
panel("inserts",2,111,396,199,138,.64)
frame(111,396,199,138)
frame(18,396,384,138)
say("hugh")
say("free")
t("names",73,546,9.6,315,true)
t("fields",45,559,8.2,345)
finish()
page(4)
black(18,37,384,123)
for j=1,80 do
 local x,y=22+(j*137%371),40+(j*j*13%117)
 box(x,y,j%3*.4+.55,j%3*.4+.55,white)
end
box(301,47,90,89,white) pic(7,306,52,80)
txt(pages[3]["end"],29,76,14.5,260,true,white)
t("atom",29,110,11,261,false,white)
frame(194,170,208,178) panel("inserts",3,195,171,136,146)
v("intro",385,178,10.6,138,false,nil,14)
t("name",199,339,8.8,193,true)
frame(18,170,167,178)
panel("inserts",4,19,194,127,126)
tag(pages[p].year,19,171,95)
v("hil",172,182,10.4,141,true)
t("clay",28,337,9,120)
t("prize",210,366,11.5,188,true)
t("music",210,431,11.4,186)
t("readers",210,493,11.5,186)
panel("inserts",5,18,367,188,183) frame(18,367,188,183)
finish()
page(5)
black(14,31,392,532)
txt("ここからはフィクションです。",28,45,8.5,300,true,white)
t("year",28,70,18.5,367,true,white)
box(25,86,370,165,white)
panel("inserts",6,25,86,180,165,.64)
v("intro",371,96,12.8,142,true,nil,28)
t("name",28,266,10,355,true,white)
t("aside",28,283,9,233,false,white,12)
t("company",237,295,8.7,150,true,white)
line(28,306,392,306,1,white)
t("lean",29,332,17.5,364,true,white)
for j=0,29 do
 local x=28+(j*73%110)
 line(x,346+j*5,x+85+(j*43%55),346+j*5,.65,".55 .55 .55")
end
box(33,358,221,141,white)
pic(12,34,359,219)
t("boom",203,354,19,80,true,white)
v("files",377,361,13,139,true,white,26)
t("result",27,517,11.5,365,true,white,15)
t("note",27,553,9,373,false,white)
finish()
page(6)
t("report",20,57,12.4,382,false,nil,19)
panel("backdrops",4,19,107,245,112,.14)
foreground(3,28,113,180,9,15,315,188,{
9,65,16,45,28,30,98,15,127,14,156,149,185,80,195,77,312,112,315,129,285,188,26,188})
frame(18,106,384,146)
t("books",25,230,9,214,true)
v("error",376,115,13,130,true,nil,25)
t("aside",24,269,10,368)
band(pages[p].bet:gsub("|",""),282,13.3)
panel("morning",1,94,320,228,228)
v("crowd",359,352,16,175,true)
frame(18,318,384,232)
v("note",52,348,14,185,true)
finish()
page(7)
-- The same question passes from a page to a screen, right to left.
local words={}
for s in pages[p]["end"]:gmatch("[^|]+") do words[#words+1]=s end
if #words~=5 then error("Page 7 needs five narration blocks separated by |") end
local function narration(s,x,y,w,h,z)
 box(x,y,w,h,white)
 frame(x,y,w,h)
 vertical(s,x+w-z-5,y+6,z,h-10)
end
local function shot(i,x,y,w,h)
 if i==2 then panel("aiFriends",1,x,y,w,h)
 else panel("finale",i,x,y,w,h) end
 frame(x,y,w,h)
end
shot(1,200,34,151,143)
say("voice")
narration(words[1]:gsub("長く","長く|"),163,35,36,147,11)
shot(2,17,34,144,143)
narration(words[2],12,89,24,95,10)
shot(3,226,190,140,140)
narration(words[3],370,184,29,149,11)
shot(4,52,190,133,140)
narration(words[4]:gsub("なのか","なのか|"),187,187,37,146,11)
narration(words[5]:gsub("終わらせる","終わらせる|"),12,188,37,150,11)
pic(14,17,349,380)
frame(16,346,388,203)
t("me",283,366,11.5,110,true,nil,16)
line(280,375,257,398,1)
line(257,398,266,395,1) line(257,398,260,389,1)
pic(15,325,553,46)
finish()
