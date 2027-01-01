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
folios[8]="5 7 m -8 15 17 15 5 7 c -10 -2 20 -2 5 7 c"
folios[9]="9 10 m 5 18 -4 10 2 7 c 10 3 12 18 8 8 c 7 4 5 2 3 0 c"
folios[0]="5 13 m -1 14 -2 0 5 0 c 11 0 12 13 5 13 c"
local function page(i)
 p=i;tex.sprint("\\noindent\\begin{picture}(0,594)")
 for j,u in tostring(i):gmatch("()(%d)") do
 raw(string.format("0 G 1 J 1 j 1.8 w .75 -.04 .04 .75 %f 11 cm %s S",206+(j-1)*9-(i>9 and 4.5 or 0),folios[tonumber(u)])) end
end
local function pic(n,x,y,w,h,fr)
 local s=math.floor(n/100);local a=n%100-1
 local sw=math.max(w/.312,h/.231)
 local xx=x+w/2-sw*((a%3+.5)/3)
 local yy=594-y-h/2-sw*(1-(math.floor(a/3)+.5)/4)
 out("\\def\\sheet{%d}\\cut{%f}{%f}{%f}{%f}{%f}{%f}{%f}",s,xx,yy,x-xx,594-y-h-yy,w,h,sw)
 if not fr then box(x,y,w,h) end
end
local function cap(k,x,y,w,h,b)
 local v=pages[p][k];local j=0
 for q in v:gmatch("[^|]+") do j=math.max(j,utf8.len(q)) end
 local z=math.min(b and 15 or 13.5,(w-4)/j)
 for q in v:gmatch("[^|]+") do
 txt(q,x+(w-utf8.len(q)*z)/2,y+z,z,w,b);y=y+z*1.29 end
end
-- Speech ovals with hand-drawn asymmetric contours.
local function say(k,x,y,w,h,right)
 local v=pages[p][k];local j,m=0,0
 for q in v:gmatch("[^|]+") do j=math.max(j,utf8.len(q));m=m+1 end
 local z=math.min(16,(h*.73)/j,w*.71/(m*1.23))
 local d=right and -1 or 1
 raw(string.format("1 g 0 G 1.2 w 1 j %d 0 0 1 %f %f cm ",d,x+w/2,594-y-h/2)..string.format("%.3f 0 0 %.3f 0 0 cm 0 50 m 30 51 51 36 50 1 c 50 -10 48 -15 44 -22 c 64 -28 l 39 -29 l 31 -42 21 -50 0 -50 c -34 -50 -50 -30 -50 0 c -51 31 -37 49 0 50 c B",w/100,h/100))
 vertical(v,x+w/2+(m-1)*z*.65-z/2,y+(h-j*z)/2,z,h,true,ink,z*1.3)
end
local function nar(k,x,y,w,h)
 local v=pages[p][k];local j,m=0,0
 for q in v:gmatch("[^|]+") do j=math.max(j,utf8.len(q));m=m+1 end
 local z=math.min(15,(h-14)/j,(w-10)/(m*1.36))
 vertical(v,x+w/2+(m-1)*z*.69-z/2,y+7,z,h,false,ink,z*1.38)
end
local function strip(n,y,h,k,w,left,b)
 local x=left and 20+w or 20
 pic(n,x,y,380-w,h)
 local t=left and 21 or 401-w
 if b then say(k,t-9,y+2,w+16,h-4,not left) else nar(k,t,y,w,h) end
end
page(1)
pic(101,20,23,380,211)
txt(pages[1].title,35,306,47,285,true)
out("\\put(277,282){\\includegraphics[width=116bp]{sig.png}}")
pic(102,84,353,245,206);say("a",21,341,88,157);nar("b",333,349,67,208)
finish()
page(2)
strip(104,22,216,"a",67)
pic(103,211,246,189,112);cap("b",17,258,185,30);cap("c",17,312,185,30)
pic(105,187,369,213,191);say("d",328,355,77,129,true)
pic(106,20,369,159,191);say("e",11,369,61,128)
finish()
page(3)
pic(107,220,22,180,131);say("a",358,15,51,112,true)
pic(108,20,22,192,131);say("c",10,12,68,148)
cap("b",20,158,380,20)
strip(109,184,124,"d",87)
pic(110,182,318,218,243);say("e",319,308,87,151,true)
pic(111,20,318,154,124);nar("f",30,446,138,121)
finish()
page(4)
pic(112,20,22,380,154)
strip(202,187,136,"a",75,true)
cap("b",20,340,380,27)
strip(201,387,175,"c",96)
finish()
page(5)
strip(204,22,316,"a",83)
pic(205,213,348,187,140);say("b",355,333,55,84,true)
pic(206,20,348,185,140);cap("c",20,506,380,34)
finish()
page(6)
pic(207,212,22,188,136);pic(209,20,22,184,136)
cap("a",205,169,195,24);cap("b",16,164,184,21)
pic(208,20,211,380,178);cap("c",20,397,380,30)
pic(212,116,441,190,122);nar("d",315,436,85,130);nar("e",18,436,92,128)
finish()
page(7)
strip(301,22,157,"a",70)
pic(302,111,189,206,155);say("b",305,178,88,152,true);say("c",18,196,89,143)
strip(303,354,207,"d",86,true,true)
finish()
page(8)
pic(304,102,23,207,166);nar("a",318,23,80,166);say("b",14,31,95,159)
strip(305,199,193,"c",92)
strip(306,402,160,"d",85,true)
finish()
page(9)
strip(307,22,147,"a",56,false,true)
pic(308,211,179,189,147);pic(309,20,179,182,147)
cap("b",205,333,195,26);cap("c",18,333,187,25)
strip(310,387,139,"d",82,true)
cap("e",20,539,380,23,true)
finish()
page(10)
pic(211,170,22,230,167);say("a",118,25,73,113);nar("b",20,23,82,160)
strip(311,198,160,"c",88)
pic(312,130,367,210,193);say("d",306,348,106,210,true);say("e",20,385,111,165)
finish()
page(11)
cap("a",20,25,380,28)
strip(401,65,192,"b",87,false,true)
pic(403,20,269,166,172);pic(402,194,269,206,172)
cap("c",20,452,380,20)
box(20,485,380,76,"0 0 0");txt(pages[11].d,149,535,20,200,true,"1 1 1")
finish()
page(12)
pic(404,216,20,184,139);pic(405,20,20,187,139)
cap("a",211,169,189,23);cap("b",20,169,185,22)
pic(406,211,196,189,135);pic(408,20,196,182,135)
cap("c",207,339,199,19);cap("d",20,339,181,20)
pic(409,20,371,380,75);cap("e",20,452,380,19)
pic(407,20,482,181,80);cap("f",205,498,199,20)
finish()
for i=13,14 do
 page(i);local u=i==13 and -420 or 0
 out("\\def\\sheet{5}\\cut{%d}{17}{%d}{0}{420}{560}{840}",u,-u)
 finish()
end
page(15)
cap("a",20,20,380,25)
pic(410,20,58,380,203);cap("b",20,269,380,21)
pic(102,237,305,163,133);say("c",339,291,75,116,true)
pic(411,20,305,149,133);nar("d",170,303,64,142)
cap("e",20,493,380,31)
finish()
page(16)
cap("a",20,33,380,23)
pic(111,141,87,138,96)
cap("b",20,200,380,23)
pic(412,32,251,356,248)
cap("c",20,515,380,25)
txt(pages[16]["end"],379,561,12,18,true)
finish()
