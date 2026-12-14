import KuriyamaMathlib.Families.TreeSlots
import KuriyamaMathlib.Families.UnaryFrames

/-! Mirror symmetry of the indexed tree serialization. Reversing a
word and interchanging opening/closing brackets preserves height and
provides suffix rigidity from the already verified prefix rigidity. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def flipBracket : Letter → Letter
  | leaf => leaf
  | binaryOpen => binaryClose
  | binaryClose => binaryOpen
  | unaryOpen => unaryClose
  | unaryClose => unaryOpen

def mirrorWord (w : Word Letter) : Word Letter := w.reverse.map flipBracket

theorem mirrorWord_append (u v : Word Letter) :
    mirrorWord (u++v) = mirrorWord v ++ mirrorWord u := by
  simp [mirrorWord,List.reverse_append,List.map_append]

theorem flipBracket_twice (a : Letter) : flipBracket (flipBracket a)=a := by
  cases a <;> rfl

theorem mirrorWord_twice (w : Word Letter) : mirrorWord (mirrorWord w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change mirrorWord (mirrorWord ([a]++w)) = a::w
    rw [mirrorWord_append,mirrorWord_append,ih]
    simp [mirrorWord,flipBracket_twice]

def Tree.mirror : {n : Nat} → Tree n → Tree n
  | _, .leaf => .leaf
  | _, .unary t => .unary t.mirror
  | _, .binary l r => .binary r.mirror l.mirror

theorem Tree.mirror_serialize {n : Nat} (t : Tree n) :
    t.mirror.serialize = mirrorWord t.serialize := by
  induction t with
  | leaf => rfl
  | unary t ih =>
    simp only [Tree.mirror,Tree.serialize,mirrorWord_append,ih]
    change [unaryOpen]++mirrorWord t.serialize++[unaryClose] =
      [unaryOpen]++(mirrorWord t.serialize++[unaryClose])
    simp only [List.append_assoc]
  | binary l r ihl ihr =>
    simp only [Tree.mirror,Tree.serialize,mirrorWord_append,ihl,ihr]
    change [binaryOpen]++mirrorWord r.serialize++mirrorWord l.serialize++[binaryClose] =
      [binaryOpen]++(mirrorWord r.serialize++(mirrorWord l.serialize++[binaryClose]))
    simp only [List.append_assoc]

theorem Tree.suffix_rigid {n m : Nat} (t : Tree n) (s : Tree m) (u v : Word Letter)
    (h : u++t.serialize = v++s.serialize) :
    n=m ∧ t.serialize=s.serialize ∧ u=v := by
  have hm := congrArg mirrorWord h
  rw [mirrorWord_append,mirrorWord_append,← t.mirror_serialize,← s.mirror_serialize] at hm
  obtain ⟨hn,ht,hu⟩ := t.mirror.prefix_rigid s.mirror (mirrorWord u) (mirrorWord v) hm
  refine ⟨hn,?_,?_⟩
  · rw [t.mirror_serialize,s.mirror_serialize] at ht
    simpa only [mirrorWord_twice] using congrArg mirrorWord ht
  · simpa only [mirrorWord_twice] using congrArg mirrorWord hu

end KuriyamaMathlib.BracketedDoubling
