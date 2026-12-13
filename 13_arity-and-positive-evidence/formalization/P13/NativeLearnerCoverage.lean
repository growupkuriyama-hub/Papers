import P13.NativeLearnerTable
import P13.MCFGQueryChart

/-! The fresh start has exactly the tested links and the raw data
constants. These constants give unconditional positive coverage
of the input sample, including words outside the name inventory. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.MCFG.FanOne P13.Lower FreeMonoid
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))
variable (hf : 0<f) (M : RowSource A f) (R : ℕ)

theorem literal_mem (x : PosWord A) (hx : x.val∈K) :
    dataLiteral B (f:=f) x∈compiledTable B s c K hf M R := by
  apply Finset.mem_union_left _
  apply Finset.mem_union_right _
  let y : {w : Word A // w∈K.filter (fun w => w≠1)} :=
    ⟨x.val,Finset.mem_filter.mpr ⟨hx,x.property⟩⟩
  exact Finset.mem_image.mpr ⟨y,Finset.mem_attach _ _,rfl⟩

theorem positive_data_covered {w : Word A} (hw : w∈K) (hn : w≠1) :
    w∈(compiled B s c K hf M R).lang := by
  let C := compiled B s c K hf M R
  let x : PosWord A := ⟨w,hn⟩
  let q := (dataLiteral B (f:=f) x).2
  have hq : q∈C.grammar.rules C.start := literal_mem B s c K hf M R x hw
  let t : Tree C.grammar C.start := .node q hq (fun i => Fin.elim0 i)
  refine ⟨t,?_⟩
  let vals (i : Fin 0) : Tuple A (C.grammar.fan (Fin.elim0 i)) :=
    (show Tree C.grammar (Fin.elim0 i) from Fin.elim0 i).eval
  have hWord (xs : List A) : spell vals (xs.map Sum.inl) = ofList xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change of a*spell vals (xs.map Sum.inl)=of a*ofList xs
      rw [ih]
  change spell vals (w.toList.map Sum.inl)=w
  rw [hWord,ofList_toList]

theorem syntax_rank : (compiled B s c K hf M R).RuleRankLE (max 1 R) := by
  intro X r hr
  change (⟨X,r⟩ : TaggedRule B f)∈compiledTable B s c K hf M R at hr
  rw [compiledTable,Finset.mem_union,Finset.mem_union] at hr
  rcases hr with (h|h)|h
  · obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
    have hRank := congrArg (fun a : TaggedRule B f => a.2.rank) he
    have hr : r.rank=a.val.1 := by
      trans (testedRule B s c K a.val (catalogue_sound B s c K M R a.val a.property).2.2).2.rank
      · exact hRank.symm
      · rcases a with ⟨⟨r,src,dst,p,x,ys⟩,ha⟩
        rfl
    rw [hr]
    exact ((catalogue_sound B s c K M R a.val a.property).1).trans (le_max_right ..)
  · obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
    have hRank := congrArg (fun a : TaggedRule B f => a.2.rank) he
    change 0=r.rank at hRank
    rw [←hRank]
    exact Nat.zero_le _
  · obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
    have hRank := congrArg (fun a : TaggedRule B f => a.2.rank) he
    change 1=r.rank at hRank
    rw [←hRank]
    exact le_max_left ..

end P13.MCFG.TupleLearning.NativeLearner
