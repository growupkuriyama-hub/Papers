import P13.BasicManuscriptExamples
import P13.ShortRepresentativeExample

open P11.FixedTyping P13.Examples

#guard Marker.typing (letter 0) == false
#guard Marker.typing (letter 1) == false
#guard Marker.typing (letter 2) == true
#guard TwoOccurrences.pabaq.toList.length + TwoOccurrences.pabaq.toList.length ==
  TwoOccurrences.pababaq.toList.length + TwoOccurrences.paq.toList.length
#guard ((ShortRepresentative.doubled (Fin.last 3)).yield.length == 8)
#guard ((ShortRepresentative.bLeaf (Fin.last 3)).yield == [true])
#guard ((ShortRepresentative.lineWalk (n:=3) 0 3 (by decide)).val.suffixWord == [true,true,true])
