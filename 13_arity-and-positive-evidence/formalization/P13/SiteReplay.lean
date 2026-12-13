import P11.LocalPeriodFramedSites

/-! The padded sites preserve one original copy at each end.
Replacement equality uses the newly proved width rigidity,
not the stronger typed-shortest hypothesis of the old proof. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {R base : ℕ}

def paddedReplacement (v : FramedSite p Y a R base) (alt : Parse G Y) : List A :=
  a++v.replacement alt++a

theorem paddedReplacement_eq (v w : FramedSite p Y a R base)
    (hW : v.width=w.width) (hPhase : v.offset%a.length=w.offset%a.length) (alt : Parse G Y) :
    paddedReplacement v alt=paddedReplacement w alt := by
  have hl : v.offset+v.width+padRight a.length (v.offset+v.width)≤R*a.length := by
    simpa only [FramedSite.offset,FramedSite.width,powerWord_length] using v.insideRight
  have hr : w.offset+v.width+padRight a.length (w.offset+v.width)≤R*a.length := by
    rw [hW]
    simpa only [FramedSite.offset,FramedSite.width,powerWord_length] using w.insideRight
  obtain ⟨h₁,h₂⟩ := equal_period_frames a hPhase hl hr
  unfold paddedReplacement FramedSite.replacement FramedSite.paddedLeft FramedSite.paddedRight
  rw [←hW,h₁,h₂]

/-- The common replacement derivation can be installed independently
at the raw nodes. The layout maintains all original nonselected
sibling subtrees by using the unchanged option in every gap. -/
theorem replay_padded_group (xs : List (FramedSite p Y a R base)) (alt : Parse G Y)
    {T : ℕ} (short : ShortChoice G T) (hne : xs≠[])
    (hDisj : xs.Pairwise (fun u v => u.hi≤v.lo))
    (hEqual : ∀ u∈xs, ∀ v∈xs, u.width=v.width ∧ u.offset%a.length=v.offset%a.length) :
    ∃ m : Mark G p,
      m.locations 0=(xs.map FramedSite.site).map (BatchSite.location alt 0) ∧
      (∀ u∈xs, ∀ v∈xs, paddedReplacement u alt=paddedReplacement v alt) ∧
      ∀ pick : ℕ→Bool, ∃ q : Parse G X,
        q.yield=(m.compile short).layout.mixedWord (fun _ => false) pick 0 := by
  have hRaw : (xs.map FramedSite.site).Pairwise (fun u v =>
      u.context.prefixWord.length+u.before.yield.length≤v.context.prefixWord.length) := by
    apply List.pairwise_map.mpr (hDisj.imp ?_)
    intro u v h
    have hu := Nat.add_sub_of_le u.insideLeft
    have hv := Nat.add_sub_of_le v.insideLeft
    have hpad := Nat.mod_le v.offset a.length
    simp only [FramedSite.hi,FramedSite.lo,FramedSite.width,FramedSite.offset,FramedSite.paddedLeft] at *
    omega
  have hNE : xs.map FramedSite.site≠[] := by
    intro h
    exact hne (List.map_eq_nil_iff.mp h)
  obtain ⟨m,hm,_,hReplay⟩ := BatchSite.same_alternative alt 0 (xs.map FramedSite.site) hNE hRaw short
  exact ⟨m,hm,fun u hu v hv => paddedReplacement_eq u v (hEqual u hu v hv).1
    (hEqual u hu v hv).2 alt,fun pick => hReplay (fun _ => false) pick⟩

end P13.OneHole
