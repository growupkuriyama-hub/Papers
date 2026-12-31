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
 local u,v=x-a*scale,594-y-(1080-b)*scale
 local clip=""
 path=path or {a,b,r,b,r,d,a,d}
 for i=1,#path,2 do clip=clip..string.format("%.3f %.3f %s ",path[i]*scale,(1080-path[i+1])*scale,i==1 and "m" or "l") end
 out("\\art{%f}{%f}{%s h}{%d}{%f}",u,v,clip,n,764.71*scale)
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
local function vertical(s,x,y,size,h,b,c,pitch)
 local col=0
 for v in s:gmatch("[^|]+") do
  local z=math.min(size,h/utf8.len(v))
  local u=x-col*(pitch or size*1.43)
  local j=0
  for _,ch in utf8.codes(v) do
   local a=utf8.char(ch)
   local q=y+j*z
   if a=="（" or a=="）" then local h=a=="（" and 1 or -1;local v=q+z*(h==1 and .74 or .26);for i=-5,4 do line(u+z*(.5+i*.09),v+h*z*i*i*.01,u+z*(.59+i*.09),v+h*z*(i+1)^2*.01,1) end
   elseif a=="ー" then line(u+z*.5,q+1,u+z*.5,q+z*.9,b and 1.35 or .85,c)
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
-- Original drawing coordinates, 765 x 1080. Per-panel offsets move both artwork and type.
local sheets={
 {72,710,70,1002,{
 {68,67,710,87,710,445,490,436,296,425,79,410},
 {500,436,710,445,710,656,487,645},
 {296,425,500,436,487,645,284,637},
 {79,410,296,425,284,637,79,623},
 {79,623,284,637,487,645,710,656,710,1008,79,1008}}},
 {37,720,90,998,{
 {462,90,720,90,720,337,455,327},
 {86,90,462,90,455,327,86,315},
 {86,315,455,327,720,337,720,589,390,573,86,555},
 {390,573,720,589,720,799,420,797,383,774},
 {86,555,390,573,383,774,352,780,37,781,37,555},
 {383,774,420,797,720,799,720,1000,376,1000},
 {37,781,352,780,383,774,376,1000,37,1000}}},
 {61,724,92,1002,{
 {60,90,725,90,725,355,394,348,60,337},
 {394,348,725,355,725,537,387,531},
 {60,337,394,348,387,531,60,525},
 {60,525,387,531,725,537,725,814,60,797},
 {60,797,725,814,725,1004,60,1004}}},
 {114,672,74,957,{
 {115,73,671,73,671,265,115,255},
 {115,255,671,265,671,433,115,422},
 {115,422,671,433,671,593,115,578},
 {115,578,671,593,671,767,115,756},
 {115,756,671,767,671,958,115,958}}},
 {69,745,93,1010,{
 {394,92,748,92,748,308,390,302},
 {68,92,394,92,390,302,68,300},
 {390,302,748,308,748,498,384,492},
 {68,300,390,302,384,492,68,489},
 {68,489,384,492,748,498,748,714,68,698},
 {68,698,748,714,748,1014,68,1014}}}
}
local S,X,Y
local shift={}
local function pos(a,b) return X+a*S,Y+b*S end
local function panel(k)
 local t=sheets[p]
 S=math.min(390/(t[2]-t[1]),524/(t[4]-t[3]))
 local offset=shift[p.."."..k] or {0,0}
 X=210-S*(t[1]+t[2])/2+offset[1]
 Y=296-S*(t[3]+t[4])/2+offset[2]
 if p==1 then Y=Y+6 end
end
local function speech(k,id,a,b,r,d,poly,style)
 panel(k)
 local s=assert(pages[p][id],id)
 local mask=poly or {a,b,r,b,r,d,a,d}
 local path={}
 for j=1,#mask,2 do
  local u,v=pos(mask[j],mask[j+1])
  path[#path+1]=string.format("%.3f %.3f %s",u,594-v,j==1 and "m" or "l")
 end
 raw("1 g "..table.concat(path," ").." h f")
 local x,y=pos(a,b)
 local w,h=(r-a)*S,(d-b)*S
 if style=="h" then txt(s,x,y+h*.84,h*.86,w,true) return end
 local cols={}
 local longest=0
 for part in s:gmatch("[^|]+") do cols[#cols+1]=part longest=math.max(longest,utf8.len(part)) end
 local n=#cols
 local z=math.min(13,w/(1.22*n-.22),h/longest)
 local pitch=math.min(1.32*z,(w-z)/math.max(1,n-1))
 for j,part in ipairs(cols) do
  local top=y+(h-z*utf8.len(part))*(style=="n" and 0 or .48)
  vertical(part,x+w/2-z/2+((n+1)/2-j)*pitch,top,z,h,style~="n")
 end
end
local function start(i)
 page(i)
 for k,path in ipairs(sheets[i][5]) do
  panel(k)
  art(i,X,Y,764.71*S,0,0,764.71,1080,path)
 end
 if i==1 then tex.sprint("\\put(284,553){\\resizebox{100bp}{!}{\\MeSignature}}") end
end
local D=speech
start(1)
D(1,"uv",404,214,462,290,{385,242,399,214,423,197,451,198,470,209,467,248,451,297,440,305,408,305,389,282})
D(1,"ok",128,231,164,292,{123,259,128,232,143,221,158,225,167,238,168,271,155,296,133,302,124,287})
D(2,"eh",631,474,657,519,{623,486,635,465,651,465,667,482,667,509,653,526,632,526,622,509})
D(3,"use",422,454,472,518,{414,482,424,461,449,448,476,455,486,470,478,503,461,524,439,529,420,515})
D(4,"try",105,442,159,510,{99,463,108,442,122,432,141,433,159,443,168,459,163,500,140,523,109,523})
D(5,"skin",574,698,649,761,{564,713,580,690,599,685,634,693,650,701,659,718,654,746,640,765,606,771,580,764,564,739})
D(5,"young",528,713,548,775,{523,742,532,715,544,707,551,718,550,760,539,778,525,772})
D(5,"habit",411,694,458,749,{396,725,411,692,433,678,457,679,471,690,469,718,458,749,437,766,415,765,397,751})
D(5,"nice",238,665,296,740,{228,704,248,670,268,656,289,663,301,683,295,712,282,740,265,749,244,748,230,724})
D(5,"start",109,667,204,850,{103,854,110,663,209,662,206,856},"n")
finish()
start(2)
D(1,"next",652,121,705,278,{642,282,649,110,710,111,707,282},"n")
D(2,"hair",141,137,181,280,{132,285,138,130,187,133,181,290},"n")
D(3,"physicist",609,390,703,551,{590,499,597,431,607,398,632,369,659,361,687,366,707,378,704,576,602,572,590,548})
D(3,"who",239,394,291,464,{234,411,253,387,281,384,297,403,295,446,279,477,249,468,233,437})
D(4,"doctor",497,630,538,702,{486,659,504,627,530,625,542,640,538,692,521,711,496,703})
D(5,"resist",306,598,374,752,{300,753,305,592,382,595,375,758},"n")
D(5,"test",109,631,150,707,{96,657,108,625,124,607,140,608,155,624,164,650,154,689,139,716,121,723,102,715})
D(5,"lifelong",43,584,81,772,{39,581,83,581,83,776,39,776},"n")
D(6,"dizzy",594,843,678,963,{585,908,590,859,604,837,635,828,674,831,691,849,687,889,667,962,650,980,618,985,590,975})
D(7,"stop",199,800,277,822,{197,815,198,803,221,797,270,801,278,816,271,823,202,822},"h")
D(7,"endure",288,801,370,918,{283,919,286,793,373,799,370,922},"n")
D(7,"give",89,817,145,960,{84,967,87,811,147,813,147,969},"n")
finish()
start(3)
D(1,"pause",294,176,318,251)
D(2,"ask",654,381,704,511,{643,436,655,397,675,372,692,371,707,382,708,442,695,504,678,522,657,513,645,483})
D(2,"loss",491,389,518,480,{486,441,500,383,519,388,523,429,513,482,490,487})
D(3,"call",284,372,361,477,{278,414,292,373,323,361,354,370,371,405,358,466,337,490,300,485,280,456})
D(4,"how",468,584,503,695,{459,631,477,572,506,581,510,626,494,701,464,692})
D(4,"no",201,636,262,775,{194,648,213,623,268,630,277,657,266,701,272,749,258,785,215,787,204,761,201,719,199,699,196,682})
D(5,"lately",515,860,573,929,{505,885,516,851,541,845,565,851,578,865,579,902,566,937,543,948,512,939})
D(5,"big",243,850,278,930,{236,882,247,843,269,841,283,861,267,930,250,939})
D(5,"choice",75,829,119,958,{72,832,110,825,133,848,124,888,114,943,100,948,91,970,72,971})
finish()
start(4)
D(1,"you",465,137,522,211,{460,168,478,133,506,131,527,153,529,187,507,222,483,219,458,199})
D(1,"want",156,124,278,222,{137,165,144,142,156,125,169,117,206,106,243,108,272,120,288,151,290,195,266,219,232,236,198,238,153,216,141,198})
D(2,"sure",607,321,631,414,{606,369,614,324,624,313,635,319,640,350,637,395,625,421,611,420,603,404})
D(2,"all",505,293,586,384,{491,332,506,296,531,282,555,281,579,290,599,315,599,344,581,379,556,395,523,390,496,369})
D(2,"change",143,292,221,392,{133,323,141,296,162,278,185,276,211,285,226,302,237,344,220,390,201,403,171,401,136,365})
D(3,"back",507,458,619,567,{502,499,510,472,535,455,565,447,605,451,619,457,627,485,624,531,611,567,585,575,549,575,514,560,502,539})
D(3,"age",311,456,390,558,{303,493,312,466,329,449,359,444,386,451,396,464,396,519,376,562,360,568,334,562,304,531})
D(3,"um",147,467,183,548,{136,507,154,463,177,458,192,522,169,556,145,549})
D(4,"belly",583,617,627,678,{572,640,582,619,601,607,618,612,635,631,636,658,622,683,601,689,579,675})
D(4,"face",449,615,505,676,{440,643,450,615,458,599,489,602,508,613,515,633,510,660,493,684,472,686,445,673})
D(4,"head",331,606,384,679,{325,635,336,610,352,599,377,602,392,616,393,647,382,678,361,689,338,685,326,665})
D(4,"silence",221,651,247,723)
D(5,"cost",485,803,607,920,{475,823,486,801,508,789,551,780,583,783,611,797,619,808,619,867,611,914,577,933,545,936,504,924,486,905,475,877,472,862})
D(5,"care",147,793,292,922,{130,841,140,806,159,785,197,774,283,785,300,800,305,851,309,859,291,914,260,935,200,934,143,926,130,899})
finish()
start(5)
D(3,"honest",398,328,460,447,{391,452,395,324,466,326,464,454},"n")
D(4,"but",337,326,359,402,{332,403,335,322,364,325,363,404},"n")
D(4,"meaning",82,326,164,464,{79,467,80,322,170,323,166,468},"n")
D(6,"goddess",638,789,720,917,{620,823,629,796,651,773,678,765,708,773,725,787,734,816,734,875,722,915,692,933,659,935,633,914})
D(6,"last",314,827,384,935,{297,879,307,849,330,815,350,807,373,815,390,836,396,889,388,923,365,948,326,949,301,919})
finish()
