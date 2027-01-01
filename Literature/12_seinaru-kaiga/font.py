from fontTools.ttLib import TTFont
from fontTools.fontBuilder import FontBuilder
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.pens.cu2quPen import Cu2QuPen
import string
source=open('main.tex').read()+open('layout.lua').read()+"﹁﹂"+string.printable
for j,kind in enumerate(['Serif-Regular','Sans-Bold']):
 a,b=kind.split('-')
 f=TTFont('/usr/share/fonts/opentype/noto/Noto'+a+'CJK-'+b+'.ttc',fontNumber=0)
 cm=f.getBestCmap()
 m={ord(c):cm[ord(c)] for c in source if ord(c) in cm}
 g=f.getGlyphSet();out={};metrics={}
 for n in ['.notdef']+sorted(set(m.values())):
  pen=TTGlyphPen(None);g[n].draw(Cu2QuPen(pen,1,reverse_direction=True));out[n]=pen.glyph();metrics[n]=f['hmtx'][n]
 fb=FontBuilder(1000,isTTF=True);fb.setupGlyphOrder(list(out));fb.setupCharacterMap(m);fb.setupGlyf(out);fb.setupHorizontalMetrics(metrics);fb.setupHorizontalHeader(ascent=880,descent=-120)
 name='Kuripage'+a;fb.setupNameTable({'familyName':name,'styleName':'Regular','fullName':name,'psName':name,'copyright':f['name'].getDebugName(0),'licenseDescription':'SIL Open Font License 1.1'})
 fb.setupOS2(sTypoAscender=880,sTypoDescender=-120,usWinAscent=1050,usWinDescent=300);fb.setupPost();fb.setupMaxp();fb.save(name+'.ttf')
 with open(name+'.lua','w') as w:
  print('return {',file=w)
  for c,n in m.items():print('[%d]={%d,%d},'%(c,fb.font.getGlyphID(n),metrics[n][0]),file=w)
  print('}',file=w)
 print(f['name'].getDebugName(0))

