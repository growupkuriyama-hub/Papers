import KuriyamaMathlib.Paper09.StrictContextObstruction

/-! Discharge the structured-pump hypothesis of prop:strict-context.
Pumping down cannot introduce a d. The two c-words (before and
after pumping down) force the loop to contain no c and to have
twice as many b's as a's. If the surviving c were outside the
repeated node, both loop pieces would be homogeneous on the same
side of c, contradicting positive growth. -/
namespace KuriyamaMathlib.ContextWitness
open LeanCfgProject.TCS1
open Letter

theorem split_marker {β : Type} {e : β} (w : List β) (h : e ∈ w) :
    ∃ u v, w=u++[e]++v := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst x
      exact ⟨[],w,rfl⟩
    · obtain ⟨u,v,hu⟩ := ih ht
      exact ⟨x::u,v,by simp only [List.cons_append,hu]⟩

theorem c_block_counts (m : Nat) :
    (block c m (2*m)).count c = 1 ∧
    (block c m (2*m)).count a = m ∧
    (block c m (2*m)).count b = 2*m := by
  simp [block,apow,bpow,List.count_replicate,List.count_singleton]

theorem c_block_no_d (m : Nat) : d ∉ block c m (2*m) := by
  simp [block,apow,bpow,List.mem_append,List.mem_replicate]

theorem no_d_in_L {w : Word Letter} (hw : w ∈ L) (hd : d ∉ w) :
    ∃ m, w = block c m (2*m) := by
  rcases hw with hc | ⟨m,n,h₁,h₂,he⟩
  · exact hc
  · exact False.elim (hd (by rw [he]; simp [block]))

theorem replicate3_split {β : Type} (e : β) (u v w : List β) (n : Nat)
    (h : u++v++w = List.replicate n e) :
    u=List.replicate u.length e ∧ v=List.replicate v.length e ∧
      w=List.replicate w.length e := by
  obtain ⟨hu,hvw⟩ := replicate_split e u (v++w) n
    (by simpa only [List.append_assoc] using h)
  obtain ⟨hv,hw⟩ := replicate_split e v w (v++w).length hvw
  exact ⟨hu,hv,hw⟩

theorem c_loop_shape (p q l r y : Word Letter) (m : Nat)
    (he : block c m (2*m) = p++(l++y++r)++q)
    (hdown : p++y++q ∈ L) (hpos : 0 < l.length+r.length) :
    ∃ i j u v k : Nat, 0 < k ∧
      p=apow i ∧ q=bpow j ∧ l=apow k ∧ r=bpow (2*k) ∧ y=block c u v := by
  have hd : d ∉ p++y++q := by
    intro hd
    have hh := c_block_no_d m
    rw [he] at hh
    simp only [List.mem_append] at hd hh
    tauto
  obtain ⟨m₀,hzero⟩ := no_d_in_L hdown hd
  have hc₁ := (c_block_counts m).1
  have ha₁ := (c_block_counts m).2.1
  have hb₁ := (c_block_counts m).2.2
  have hc₀ := (c_block_counts m₀).1
  have ha₀ := (c_block_counts m₀).2.1
  have hb₀ := (c_block_counts m₀).2.2
  rw [he] at hc₁ ha₁ hb₁
  rw [← hzero] at hc₀ ha₀ hb₀
  simp only [List.count_append] at hc₁ ha₁ hb₁ hc₀ ha₀ hb₀
  have hbal : l.count b+r.count b=2*(l.count a+r.count a) := by omega
  have hc : c ∈ p++y++q := by
    rw [hzero]
    simp [block]
  simp only [List.mem_append] at hc
  have hy : c ∈ y := by
    rcases hc with (hp | hy) | hq
    · obtain ⟨u,v,hp⟩ := split_marker p hp
      have hh : u++[c]++(v++l++y++r++q) = apow m++[c]++bpow (2*m) := by
        simpa only [hp,block,List.append_assoc] using he.symm
      obtain ⟨_,hb⟩ := unique_marker_cut hh
        (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
      obtain ⟨_,hl,hr₀⟩ := replicate3_split b v l (y++r++q) (2*m)
        (by simpa only [List.append_assoc,bpow] using hb)
      obtain ⟨_,hr,_⟩ := replicate3_split b y r q (y++r++q).length hr₀
      have hh : l.count a=0 ∧ r.count a=0 ∧ l.count b=l.length ∧ r.count b=r.length := by
        constructor
        · rw [hl]
          simp [List.count_replicate]
        · constructor
          · rw [hr]
            simp [List.count_replicate]
          · constructor
            · conv_lhs => rw [hl]
              simp
            · conv_lhs => rw [hr]
              simp
      omega
    · exact hy
    · obtain ⟨u,v,hq⟩ := split_marker q hq
      have hh : (p++l++y++r++u)++[c]++v = apow m++[c]++bpow (2*m) := by
        simpa only [hq,block,List.append_assoc] using he.symm
      obtain ⟨ha,_⟩ := unique_marker_cut hh
        (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
      obtain ⟨_,hl,hr₀⟩ := replicate3_split a p l (y++r++u) m
        (by simpa only [List.append_assoc,apow] using ha)
      obtain ⟨_,hr,_⟩ := replicate3_split a y r u (y++r++u).length hr₀
      have hh : l.count b=0 ∧ r.count b=0 ∧ l.count a=l.length ∧ r.count a=r.length := by
        constructor
        · rw [hl]
          simp [List.count_replicate]
        · constructor
          · rw [hr]
            simp [List.count_replicate]
          · constructor
            · conv_lhs => rw [hl]
              simp
            · conv_lhs => rw [hr]
              simp
      omega
  obtain ⟨u,v,hyEq⟩ := split_marker y hy
  have hh : (p++l++u)++[c]++(v++r++q) = apow m++[c]++bpow (2*m) := by
    simpa only [hyEq,block,List.append_assoc] using he.symm
  obtain ⟨ha,hb⟩ := unique_marker_cut hh
    (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
  obtain ⟨hp,hl,hu⟩ := replicate3_split a p l u m ha
  obtain ⟨hv,hr,hq⟩ := replicate3_split b v r q (2*m) hb
  have hla : l.count a=l.length := by
    conv_lhs => rw [hl]
    simp
  have hlb : l.count b=0 := by rw [hl]; simp [List.count_replicate]
  have hra : r.count a=0 := by rw [hr]; simp [List.count_replicate]
  have hrb : r.count b=r.length := by
    conv_lhs => rw [hr]
    simp
  have hlen : r.length=2*l.length := by omega
  refine ⟨p.length,q.length,u.length,v.length,l.length,by omega,hp,hq,hl,?_,?_⟩
  · change r=List.replicate (2*l.length) b
    rw [← hlen]
    exact hr
  · change y=List.replicate u.length a++[c]++List.replicate v.length b
    exact hyEq.trans (congrArg₂ List.append (congrArg (fun x => x++[c]) hu) hv)

theorem no_veryWeakFrame_constant_nonempty {N M : Type} [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (obs : Word Letter → M) (τ : N → M)
    (hL : grammarLanguage R I=L) (hR : FiniteRulePresentation R)
    (hSame : ∀ u v : Word Letter, u ≠ [] → v ≠ [] → obs u=obs v)
    (k : Nat) : ¬ VeryWeakFrame R I obs τ k := by
  classical
  rintro ⟨X,hX,hgen⟩
  choose C hcard he using hgen
  have hEq : X=fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter)) ∩ fiber obs (τ A) :=
    funext he
  rw [hEq] at hX
  obtain ⟨P,hP⟩ := hR
  let ρ := P.sup (fun p => p.2.length)
  have hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ := by
    intro A rhs hr
    exact Finset.le_sup (f := fun p : N × List (MixedSymbol N Letter) => p.2.length)
      ((hP A rhs).mpr hr)
  let m := (max ρ 1)^(Fintype.card N)+1
  have hm : block c m (2*m) ∈ grammarLanguage R I := by
    rw [hL]
    exact Or.inl ⟨m,rfl⟩
  have hlen : (max ρ 1)^(Fintype.card N) < (block c m (2*m)).length := by
    simp only [block,apow,bpow,List.length_append,List.length_replicate,List.length_singleton]
    dsimp [m]
    omega
  obtain ⟨A,p,q,l,r,y,hr,hl,hy,hw,hpos⟩ := reachable_pumping R I ρ hρ _ hm hlen
  have hdown := reaching_context_sound R I _ (leastClosed_spp R I) hr y hy
  rw [hL] at hdown
  obtain ⟨p₀,q₀,u,v,i,hi,hp,hq,hle,hri,hye⟩ := c_loop_shape p q l r y m hw hdown hpos
  rw [hp,hq] at hr
  rw [hle,hri] at hl
  rw [hye] at hy
  exact no_frame_family_of_structured_pump R I obs τ C hL hX hSame A p₀ q₀ i u v hi hr hl hy

def trivialTyping : FiniteSemigroupTyping Letter Unit where
  letter := fun _ => ()
  onto := by intro s; cases s; exact ⟨a,[],rfl⟩

theorem trivial_nonempty {w : Word Letter} (hw : w ≠ []) :
    trivialTyping.eval w = some () := by
  cases w with
  | nil => contradiction
  | cons e w =>
    change some _=some ()
    congr

theorem L_not_coarse_veryWeak (k : Nat) :
    L ∉ LanguageClass trivialTyping.observation .veryWeakFrame k := by
  rintro ⟨N,hN,R,I,τ,hR,hL,ht,hF⟩
  letI : Fintype N := hN
  exact no_veryWeakFrame_constant_nonempty R I trivialTyping.eval τ hL hR
    (fun u v hu hv => (trivial_nonempty hu).trans (trivial_nonempty hv).symm) k hF

theorem L_not_untyped_veryWeak (k : Nat) :
    L ∉ LanguageClass (untypedObservation Letter) .veryWeakFrame k := by
  rintro ⟨N,hN,R,I,τ,hR,hL,ht,hF⟩
  letI : Fintype N := hN
  exact no_veryWeakFrame_constant_nonempty R I forgetObservation τ hL hR
    (fun _ _ _ _ => rfl) k hF

def indicatorRefinement : ObservationRefinement trivialTyping.observation indicatorTyping.observation where
  factor := Option.map (fun _ => ())
  factor_eval := by
    intro w
    cases w with
    | nil => rfl
    | cons e w =>
      change some _=some ()
      congr

theorem frame_strict_veryWeak (k : Nat) (hk : 1 ≤ k) :
    LanguageClass trivialTyping.observation .veryWeakFrame k ⊂
      LanguageClass indicatorTyping.observation .veryWeakFrame k := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨veryWeak_frame_class_monotone indicatorRefinement k,?_⟩
  intro he
  have h := L_fine_veryWeak k hk
  rw [← he] at h
  exact L_not_coarse_veryWeak k h

theorem frame_strict_strong (k : Nat) (hk : 1 ≤ k) :
    LanguageClass trivialTyping.observation .strongFrame k ⊂
      LanguageClass indicatorTyping.observation .strongFrame k := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨strong_frame_class_monotone indicatorRefinement k,?_⟩
  intro he
  have h := L_fine_strong k hk
  rw [← he] at h
  obtain ⟨N,hN,R,I,τ,hR,hL,ht,hF⟩ := h
  apply L_not_coarse_veryWeak k
  exact ⟨N,hN,R,I,τ,hR,hL,ht,⟨LeastClosedLanguage R,leastClosed_spp R I,hF⟩⟩

end KuriyamaMathlib.ContextWitness
