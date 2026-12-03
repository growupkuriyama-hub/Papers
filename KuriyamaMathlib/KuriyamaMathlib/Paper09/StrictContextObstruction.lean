import KuriyamaMathlib.Paper09.StrictContextGrammar
import KuriyamaMathlib.Paper09.StrictKernelClosures
import KuriyamaMathlib.CFG.ClosedContextPumping

/-! Negative half of prop:strict-context, conditional only on the
structured reachable pump obtained from a long c-word. The separate
extraction lemma must discharge that hypothesis from reachable_pumping. -/
namespace KuriyamaMathlib.ContextWitness
open LeanCfgProject.TCS1
open Letter

theorem replicate_split {β : Type} (e : β) (u v : List β) (n : Nat)
    (h : u++v = List.replicate n e) :
    u = List.replicate u.length e ∧ v = List.replicate v.length e := by
  induction u generalizing n with
  | nil =>
    have hv : v = List.replicate n e := h
    have hl : v.length=n := by simpa using congrArg List.length hv
    exact ⟨rfl,by rw [hl]; exact hv⟩
  | cons x u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have he : x::(u++v) = e::List.replicate n e := h
      obtain ⟨hx,ht⟩ := List.cons.inj he
      obtain ⟨hu,hv⟩ := ih n ht
      exact ⟨by simp only [List.length_cons,List.replicate_succ,hx,← hu],hv⟩

theorem c_context_shape (u v : Word Letter) (i j : Nat)
    (h : u++block c i j++v ∈ L) :
    u=apow u.length ∧ v=bpow v.length := by
  rcases h with ⟨m,he⟩ | ⟨m,n,_,_,he⟩
  · have he' : (u++apow i)++[c]++(bpow j++v) =
        apow m++[c]++bpow (2*m) := by
      simpa only [block,List.append_assoc] using he
    obtain ⟨hl,hr⟩ := unique_marker_cut he'
      (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
    exact ⟨(replicate_split a u (apow i) m hl).1,
      (replicate_split b (bpow j) v (2*m) hr).2⟩
  · have hc : c ∈ u++block c i j++v := by simp [block,List.mem_append]
    rw [he] at hc
    simp [block,apow,bpow,List.mem_append,List.mem_replicate] at hc

theorem d_block_iff (m n : Nat) : block d m n ∈ L ↔ n ≤ m ∧ m ≤ 2*n := by
  constructor
  · rintro (⟨i,he⟩ | ⟨i,j,h₁,h₂,he⟩)
    · have hd : d ∈ block d m n := by simp [block]
      rw [he] at hd
      simp [block,apow,bpow,List.mem_append,List.mem_replicate] at hd
    · have he' : apow m++[d]++bpow n = apow i++[d]++bpow j := he
      obtain ⟨hl,hr⟩ := unique_marker_cut he'
        (by simp [apow,List.mem_replicate]) (by simp [bpow,List.mem_replicate])
      have hm : m=i := by simpa [apow] using congrArg List.length hl
      have hn : n=j := by simpa [bpow] using congrArg List.length hr
      omega
  · intro h
    exact Or.inr ⟨m,n,h.1,h.2,rfl⟩

theorem pump_d_block (i m n t : Nat) :
    pumpWord (apow i) (bpow (2*i)) (block d m n) t =
      block d (t*i+m) (n+2*(t*i)) := by
  induction t with
  | zero => simp [pumpWord]
  | succ t ih =>
    rw [pumpWord,ih,block_wrap,Nat.succ_mul]
    congr 1 <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega

theorem no_frame_family_of_structured_pump {N M : Type}
    (R : MixedRules N Letter) (I : Set N) (obs : Word Letter → M) (τ : N → M)
    (C : N → Finset (Context Letter))
    (hL : grammarLanguage R I = L)
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter)) ∩ fiber obs (τ A)))
    (hSame : ∀ u v : Word Letter, u ≠ [] → v ≠ [] → obs u=obs v)
    (A : N) (p q i m n : Nat) (hi : 0 < i)
    (hreach : ReachingContext R I A (apow p) (bpow q))
    (hloop : LocalContext R A A (apow i) (bpow (2*i)))
    (hy : block c m n ∈ LeastClosedLanguage R A) : False := by
  classical
  let X := fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter)) ∩ fiber obs (τ A)
  have hx : block c m n ∈ X A := leastClosed_subset R hC.1 A hy
  let B := (C A).sup (fun c => c.1.length+c.2.length)
  let k := B+1
  have hne (e : Letter) (m n : Nat) : block e m n ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [block,apow,bpow] at hl
  have hz : block d (3*k) (2*k) ∈ X A := by
    refine ⟨?_,?_⟩
    · intro f hf
      have h := hx.1 f hf
      rw [hL] at h ⊢
      obtain ⟨hp,hq⟩ := c_context_shape f.1 f.2 m n h
      have hb : f.1.length+f.2.length ≤ B := Finset.le_sup (f := fun c : Context Letter => c.1.length+c.2.length) hf
      have he : f.1++block d (3*k) (2*k)++f.2 =
          apow f.1.length++block d (3*k) (2*k)++bpow f.2.length :=
        congrArg₂ List.append (congrArg (fun u => u++block d (3*k) (2*k)) hp) hq
      rw [he,block_wrap,d_block_iff]
      dsimp [k]
      omega
    · change obs (block d (3*k) (2*k))=τ A
      exact (hSame _ _ (hne _ _ _) (hne _ _ _)).trans hx.2
  let t := p+3*k+1
  have ht : t ≤ t*i := by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ i by omega)
  have hpump := closed_context_pump R X hC.1 A _ _ _ hloop hz t
  have hbad := reaching_context_sound R I X hC hreach _ hpump
  rw [pump_d_block,block_wrap,hL,d_block_iff] at hbad
  change p+3*k+1 ≤ t*i at ht
  omega

end KuriyamaMathlib.ContextWitness
