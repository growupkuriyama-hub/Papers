import P13.ShortestCompletionSlot

/-! Sum the locally certified slot costs in the one actual
shortest completion, preserving the fixed marks and all
independent tests. The absolute parse height is explicit. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole P13.Observation

variable {A S T N : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]
variable [Fintype N] [DecidableEq N] {G : BinaryCFG N A}

def FamilyCovered (C : Tests T) (pat : List (Atom A T)) : Prop :=
  ∀ test, Atom.slot test ∈ pat → test∈C

theorem one_hole_pattern_length (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ U : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {J : BinaryCFG Q A}
      {X : Q} (p : Parse J X) (_ : X∈J.initial)
      (_ : SubOne J.lang s) {τ : ℕ} (_ : ShortChoice J τ) (_ : 0<τ)
      (pat : List (Atom A T)), FamilyCovered C pat →
      Realizes t pat (FreeMonoid.ofList p.yield) →
      (∀ w∈J.lang, Realizes t pat w → p.yield.length≤w.length) →
      let H := (2*p.height+1)*τ
      let P := (2*p.height+1+Fintype.card Q)*τ
      p.yield.length≤pat.length*(1+U*(H+1+(Fintype.card Q^2*P^2)^(allImageRanks S).card)) := by
  obtain ⟨U,hLocal⟩ := shortest_slot_bound s t onto C hFC
  refine ⟨U,?_⟩
  intro Q _ _ J X p hX hSub τ short hτ pat hc happ hMin
  let H := (2*p.height+1)*τ
  let P := (2*p.height+1+Fintype.card Q)*τ
  let K := U*(H+1+(Fintype.card Q^2*P^2)^(allImageRanks S).card)
  have bySlot (front tail : List (Atom A T)) (pre w post : Word A) (test : Set T)
      (hPat : pat=front++Atom.slot test::tail)
      (hWord : FreeMonoid.ofList p.yield=pre*w*post)
      (hF : Realizes t front pre) (hT : Realizes t tail post) (hW : passes t test w) :
      w.length≤K := by
    have hTest := hc test (hPat ▸ List.mem_append_right _ List.mem_cons_self)
    have hm' (v : Word A) (hv : v∈J.lang) (hFit : Realizes t (front++Atom.slot test::tail) v) :
        p.yield.length≤v.length := hMin v hv (hPat ▸ hFit)
    obtain ⟨hR,hOld,hCut,hWordMin⟩ :=
      shortest_completion_slot p hX short t hWord hF hT hW hm'
    have hMinSlot : SlotMinimum t J.lang
        (FreeMonoid.ofList (ParseChange.unchanged p pre.length (pre.length+w.length)).factor) := by
      rwa [slot_factor_eq p hWord]
    have hh := hLocal p (ParseContext.hole : ParseContext J X X) hX hSub short hτ
      (l:=pre.length) (r:=pre.length+w.length) (Nat.le_add_right _ _) hR test hTest hOld hCut hMinSlot
    simpa only [K,H,P,Nat.add_sub_cancel_left] using hh
  have accumulate {tail : List (Atom A T)} {r : Word A} (hR : Realizes t tail r) :
      ∀ (front : List (Atom A T)) (pre : Word A), pat=front++tail →
        FreeMonoid.ofList p.yield=pre*r → Realizes t front pre → r.length≤tail.length*(1+K) := by
    induction hR with
    | nil =>
      intro front pre hp hw hF
      simp
    | @letter a tail r hR ih =>
      intro front pre hp hw hF
      have ha := Realizes.letter a (Realizes.nil (t:=t))
      have hOne : Realizes t [Atom.letter a] (FreeMonoid.of a) := by simpa only [mul_one] using ha
      have hPat : pat=(front++[Atom.letter a])++tail := by simpa [List.append_assoc] using hp
      have hW : FreeMonoid.ofList p.yield=(pre*FreeMonoid.of a)*r := by rwa [mul_assoc]
      have hh := ih (front++[Atom.letter a]) (pre*FreeMonoid.of a) hPat hW (hF.concat hOne)
      simp only [FreeMonoid.length_mul,FreeMonoid.length_of,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | @slot test a tail r ha hR ih =>
      intro front pre hp hw hF
      have hOne : Realizes t [Atom.slot test] a.val := by
        simpa only [mul_one] using Realizes.slot test a ha (Realizes.nil (t:=t))
      have hPat : pat=(front++[Atom.slot test])++tail := by simpa [List.append_assoc] using hp
      have hW : FreeMonoid.ofList p.yield=(pre*a.val)*r := by rwa [mul_assoc]
      have hLoc := bySlot front tail pre a.val r test hp hW hF hR ⟨a,rfl,ha⟩
      have hh := ih (front++[Atom.slot test]) (pre*a.val) hPat hW (hF.concat hOne)
      simp only [FreeMonoid.length_mul,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact accumulate happ [] (1 : Word A) rfl (one_mul (FreeMonoid.ofList p.yield)).symm Realizes.nil

end P13.Completion
