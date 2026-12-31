local pages,p={},0
for s in io.lines("main.tex") do
 if s:match("^## ") then p=p+1 pages[p]={} end
 local k,v=s:match("^%- (%w+) (.+)")
 if k then pages[p][k]=v end
end
local function out(s,...) tex.sprint(string.format(s,...)) end
local ink="0.08 0.075 0.07"
local red="0.69 0.18 0.09"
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
local function page(i)
 p=i
 tex.sprint("\\noindent\\begin{picture}(0,594)")
 if i>1 then txt("１６７年の孤独",21,20,8,140,true,red) end
 if i>=5 then txt("作中の未来　／　フィクション",264,20,8,134,true,red) end
 if i>1 then line(21,27,399,27,.7) end
 line(21,571,399,571,.6)
 txt("0"..i,205,585,9,30,true,red)
end
local function finish() tex.sprint("\\end{picture}\\par\\newpage") end
local function balloon(x,y,w,h,tail)
 local r=12
 raw(string.format("1 g 0 G 1.4 w %f %f m %f %f l %f %f %f %f v %f %f l %f %f %f %f v %f %f l %f %f l %f %f l %f %f l %f %f %f %f v %f %f l %f %f %f %f v h B",x+r,594-y,x+w-r,594-y,x+w,594-y,x+w,594-y-r,x+w,594-y-h+r,x+w,594-y-h,x+w-r,594-y-h,tail+10,594-y-h,tail-5,594-y-h-11,tail,594-y-h,x+r,594-y-h,x,594-y-h,x,594-y-h+r,x,594-y-r,x,594-y,x+r,594-y))
end
page(1)
t("series",23,22,10,150,true,red)
t("title",19,61,36,300,true)
t("author",276,61,9,123)
line(21,72,399,72,2)
art(1,27,84,233,285,146,678,349,{285,146,676,146,676,347,285,347})
box(134,102,47,44,"1 1 1")
t("year",268,107,16,124,true,red)
t("intro",268,132,12.5,127)
t("name",26,216,9,220,true)
t("aside",26,231,8.7,365)
box(21,78,378,161)
t("primes",24,260,12,374,true,red)
t("zeta",24,286,11.6,224)
t("note",24,347,10,215,true)
line(256,324,385,324,.8) line(290,342,290,272,.8) line(331,272,331,340,.7,red)
for _,v in ipairs({315,301,291,279,273}) do box(329,v,4,4,red) end
txt("０",286,337,8,10,true) txt("½",327,337,9,12,true) txt("Re",370,337,9,18,true)
txt("Im",274,278,9,24,true)
txt("非自明な零点　Re(s) = ½",257,356,9,139,true)
line(21,366,399,366,1.3)
art(1,24,377,140,142,498,369,698,{142,695,185,648,214,611,203,577,211,510,267,498,313,511,306,622,306,647,343,661,367,698})
t("hil",173,389,11.2,218)
t("david",24,515,9,149,true)
t("student",24,531,8.6,150)
balloon(167,459,232,62,182)
t("quote",177,482,11.5,213,true)
t("tokyo",24,556,9.5,370,false,red)
finish()
page(2)
t("year",22,62,23,370,true,red)
t("intro",23,103,14.2,211)
art(1,236,43,157,482,723,635,961,{485,805,531,791,555,803,586,723,632,723,634,962,481,962})
t("name",22,203,9.3,205,true)
t("aside",22,224,9.5,206)
line(22,254,205,254,1)
line(23,262,111,262,.5,red)
t("letter",23,326,21,369,true)
line(21,347,399,347,2,red)
art(1,22,360,149,201,797,327,945)
t("setup",187,391,13,208)
t("joke",187,476,12.3,208,true)
box(21,359,378,177)
t("note",23,556,9,375,false,red)
finish()
page(3)
t("intro",22,53,12.5,377,true)
art(2,23,68,218,215,102,585,356,{215,166,268,166,272,151,337,147,349,160,351,200,355,237,369,267,379,271,391,263,406,258,425,264,439,248,446,156,448,101,581,101,577,357,225,352,227,261,215,236})

txt("真空管 →",113,119,8,42,true,red)
t("machine",250,87,11.6,144)
t("aside",250,169,9.1,141)
t("name",24,231,10.2,370,true)
t("parts",24,248,9,372)
t("enigma",24,265,9,374,false,red,12.6)
line(21,304,399,304,1.6)
t("year",22,326,11,376,true)
art(2,85,394,224,371,500,637,640,{371,527,386,533,407,539,447,540,468,512,479,502,526,516,549,512,590,495,634,501,638,636,371,636})
balloon(206,334,188,60,278)
balloon(25,346,171,52,130)
t("hugh",223,351,11.5,163,true)
t("free",43,366,11.6,147,true)
t("names",81,521,9.6,303,true)
t("fields",56,534,8.2,337)
t("end",23,558,12,373,true,red)
finish()
page(4)
art(2,23,37,59,169,473,269,570)
t("atom",94,56,11,296,true)
line(21,99,399,99,1)
art(2,23,106,95,407,791,585,1012)
t("intro",131,119,11,259)
t("name",131,197,9.8,255,true)
box(21,33,378,189)
t("clay",267,235,8.4,115,true)
t("year",24,257,18,199,true,red)
t("hil",24,285,12.3,207)
t("prize",24,339,12.4,205)
art(2,267,240,107,171,769,325,1008)
line(21,412,399,412,1.6)
art(3,23,420,161,390,132,660,351,{390,132,510,132,527,185,527,236,654,236,660,350,390,350})
t("music",193,447,12.5,211,true)
t("readers",193,503,12.1,211)
finish()
page(5)
t("year",21,66,18.8,376,true,red)
art(3,24,85,199,75,152,328,348,{75,152,226,152,226,240,259,261,265,295,328,300,328,348,75,348})
t("intro",230,104,12.6,165)
t("company",230,210,8.7,163)
t("name",23,259,9.6,372,true)
t("aside",23,277,9.4,373,false,red,13)
line(21,304,399,304,1.6)
t("lean",22,335,16.7,375,true)
art(3,25,357,182,252,397,557,591)
t("files",219,375,11.4,174)
t("result",219,451,11.5,174,true)
t("note",24,553,10,370,false,red)
finish()
page(6)
t("report",22,52,12.2,377)
art(3,25,103,146,260,634,566,805,{260,650,374,634,393,692,455,693,566,742,536,805,262,805})
t("books",24,202,8.6,151)
t("error",184,117,11.7,210,true)
t("bet",184,182,11,214)
t("aside",23,240,9.2,376,false,red)
t("note",23,258,9.5,373)
line(21,273,399,273,1.5)
balloon(21,286,127,34,71)
t("voice",36,309,12.2,105,true)
t("end",22,354,12.4,375)
art(3,23,407,299,73,826,467,1032,{73,826,335,826,335,910,464,910,464,1032,73,1032})
t("me",235,428,10,140,true,red,13)
line(232,439,211,446,1,red)
line(211,446,216,440,1,red)
line(211,446,219,448,1,red)
art(3,330,530,59,175,1040,259,1069)
box(21,405,378,159)
finish()
