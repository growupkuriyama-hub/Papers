import P13.NativeCappedCounts
import P13.MCFGChartBounds

/-! Charge the actual compiled rule syntax, not just its rule count.
Every tested rule's literals are paid for by a passing displayed
example, for the identity and the length-preserving reduction alike. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.MCFG.FanOne
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance grammarChargeWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))
variable (hf : 0<f) (M : RowSource A f) (R : ℕ)

theorem tested_literals_le {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (keep : ∀ w : Word A,(c w).length=w.length) (p : Operation A r src dst)
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (pass : (x,ys)∈namesTable B s c K p) :
    letters (List.ofFn p.val.body).flatten≤maximumLength K := by
  obtain ⟨_,_,_,E,_,_,_,_,hE⟩ := (names_exact B s c K p x ys).mp pass
  have hL := maximumLength_spec hE
  rw [keep,length_fill,sum_rule_weight] at hL
  omega

omit [DecidableEq A] in
theorem tested_symbols_count {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) :
    (readVars (List.ofFn p.val.body).flatten).length≤f*r := by
  rw [p.val.linear.length_eq]
  unfold enumerate
  simp only [List.length_flatten,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn]
  exact constraints_sum src

theorem raw_data_rule_cost (w : PosWord A) :
    ruleCost (H:=(compiled B s c K hf M R).grammar) (dataLiteral B (f:=f) w)=w.val.length+1 := by
  have hL (a : List A) : letters
      (a.map (Sum.inl : A→Symbol A (fun j => fan B ((dataLiteral B (f:=f) w).2.child j))))=a.length := by
    induction a with
    | nil => rfl
    | cons x a ih =>
      change 1+letters (a.map Sum.inl)=a.length+1
      rw [ih,Nat.add_comm]
  have hV (a : List A) :
      readVars (a.map (Sum.inl : A→Symbol A (fun j => fan B ((dataLiteral B (f:=f) w).2.child j))))=[] := by
    induction a with
    | nil => rfl
    | cons x a ih => exact ih
  unfold ruleCost
  change 1+0+letters (List.ofFn fun _ : Fin 1 => w.val.toList.map Sum.inl).flatten+
    (readVars (List.ofFn fun _ : Fin 1 => w.val.toList.map Sum.inl).flatten).length=_
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [hL,hV,List.length_nil]
  change 1+w.val.length=w.val.length+1
  exact Nat.add_comm _ _

theorem compiled_rule_cost {q : TaggedRule B f} (hQ : q∈compiledTable B s c K hf M R)
    (keep : ∀ w : Word A,(c w).length=w.length) :
    ruleCost (H:=(compiled B s c K hf M R).grammar) q ≤
      3+R+maximumLength K+f*R := by
  rcases Finset.mem_union.mp hQ with hQ|hQ
  · rcases Finset.mem_union.mp hQ with hQ|hQ
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hQ
      have hs := catalogue_sound B s c K M R a.val a.property
      have hL := tested_literals_le B s c K keep a.val.2.2.2.1 _ _ hs.2.2
      have hV := tested_symbols_count a.val.2.2.2.1
      have hR := hs.1
      have hF := Nat.mul_le_mul_left f hR
      rcases a with ⟨⟨r,src,dst,p,x,ys⟩,ha⟩
      change 1+r+letters (List.ofFn p.val.body).flatten+
        (readVars (List.ofFn p.val.body).flatten).length≤_
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hR 1) hL) (hV.trans hF)).trans
        (by omega)
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hQ
      rw [raw_data_rule_cost B s c K hf M R]
      have h : w.val.length≤maximumLength K := maximumLength_spec ((Finset.mem_filter.mp w.property).1)
      change w.val.length+1≤_
      omega
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hQ
    change 3≤_
    omega

theorem compiled_size
    (keep : ∀ w : Word A,(c w).length=w.length)
    (B₀ : ℕ) (hRules : (compiledTable B s c K hf M R).card≤B₀) :
    letI := labelFintype (f:=f) B
    (compiled B s c K hf M R).g≤1+f*(B.card+1)^f+B₀*(3+R+maximumLength K+f*R) := by
  letI := labelFintype (f:=f) B
  have hN := label_count (f:=f) B
  have hCost :
      (∑ q∈compiledTable B s c K hf M R,ruleCost (H:=(compiled B s c K hf M R).grammar) q)
        ≤B₀*(3+R+maximumLength K+f*R) := by
    calc
      _ ≤ ∑ _q∈compiledTable B s c K hf M R, (3+R+maximumLength K+f*R) :=
        Finset.sum_le_sum (fun q hq => compiled_rule_cost B s c K hf M R hq keep)
      _ = _*(3+R+maximumLength K+f*R) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hRules
  change max 1 (Fintype.card (Label B f)+_)≤_
  exact max_le (by omega) (Nat.add_le_add hN hCost)

end P13.MCFG.TupleLearning.NativeLearner
