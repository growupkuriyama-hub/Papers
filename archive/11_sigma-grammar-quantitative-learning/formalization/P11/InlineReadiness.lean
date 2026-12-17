import P11.InlineSymbolic

namespace P11.GroundTrees.MarkerDecoder

mutual
  theorem subst_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ o p, SourceReady ranks env o → substOuter rho o = some p → SourceReady ranks env p
    | .param i,p,_,hp => H i p hp
    | .term f os,p,hr,hp => by
      cases h : substOuterForest rho os with
      | none => simp [substOuter,h] at hp
      | some ps =>
        have e : .term f ps = p := by simpa [substOuter,h] using hp
        subst p
        have h' := substForest_ready ranks env rho H os ps hr.2 h
        exact ⟨by simpa [h'.2] using hr.1,h'.1⟩
    | .call i os,p,hr,hp => by
      cases h : substOuterArgs rho os with
      | none => simp [substOuter,h] at hp
      | some ps =>
        have e : .call i ps = p := by simpa [substOuter,h] using hp
        subst p
        obtain ⟨hh,hk⟩ := substArgs_ready ranks env rho H os ps hr.2.1 h
        have hl : ps.length = os.length := by simpa using congrArg List.length hk
        exact ⟨by simpa [hk,hl] using hr.1,hh,by simpa [hl] using hr.2.2⟩
  theorem substForest_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceForestReady ranks env os → substOuterForest rho os = some ps →
        SourceForestReady ranks env ps ∧ ps.length = os.length
    | [],ps,_,h => by cases h; exact ⟨trivial,rfl⟩
    | o::os,ps,hr,h => by
      cases h₁ : substOuter rho o with
      | none => simp [substOuterForest,h₁] at h
      | some p =>
        cases h₂ : substOuterForest rho os with
        | none => simp [substOuterForest,h₁,h₂] at h
        | some qs =>
          have e : p::qs = ps := by simpa [substOuterForest,h₁,h₂] using h
          subst ps
          have ht := substForest_ready ranks env rho H os qs hr.2 h₂
          exact ⟨⟨subst_ready ranks env rho H o p hr.1 h₁,ht.1⟩,by simp [ht.2]⟩
  theorem substArgs_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceArgsReady ranks env os → substOuterArgs rho os = some ps →
        SourceArgsReady ranks env ps ∧ ps.map Prod.fst = os.map Prod.fst
    | [],ps,_,h => by cases h; exact ⟨trivial,rfl⟩
    | (j,o)::os,ps,hr,h => by
      cases h₁ : substOuter rho o with
      | none => simp [substOuterArgs,h₁] at h
      | some p =>
        cases h₂ : substOuterArgs rho os with
        | none => simp [substOuterArgs,h₁,h₂] at h
        | some qs =>
          have e : (j,p)::qs = ps := by simpa [substOuterArgs,h₁,h₂] using h
          subst ps
          have ht := substArgs_ready ranks env rho H os qs hr.2 h₂
          exact ⟨⟨subst_ready ranks env rho H o p hr.1 h₁,ht.1⟩,by simp [ht.2]⟩
end

theorem ready_args_mem {ranks : Nat → Option Nat} {env : Nat → Option Tree}
    {ps : List (Nat × Outer)} (H : SourceArgsReady ranks env ps)
    {a : Nat × Outer} (ha : a ∈ ps) : SourceReady ranks env a.2 := by
  induction ps with
  | nil => simp at ha
  | cons p ps ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact H.1
    · exact ih H.2 ha

mutual
  theorem inline_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ o p, SourceReady ranks (symbolicInput env rho) o →
        inlineSymbolic rho o = some p → SourceReady ranks env p
    | .param i,p,_,hp => by have e : .param i = p := Option.some.inj hp; subst p; trivial
    | .term f os,p,hr,hp => by
      cases he : inlineSymbolicForest rho os with
      | none => simp [inlineSymbolic,he] at hp
      | some qs =>
        have e : .term f qs = p := by simpa [inlineSymbolic,he] using hp
        subst p
        have hh := inlineForest_ready ranks env rho H os qs hr.2 he
        exact ⟨by simpa [hh.2] using hr.1,hh.1⟩
    | .call i os,p,hr,hp => by
      cases hi : rho i with
      | none => simp [inlineSymbolic,hi] at hp
      | some q =>
        cases hq : inlineSymbolicArgs rho os with
        | none => simp [inlineSymbolic,hi,hq] at hp
        | some qs =>
          have hf := inlineArgs_ready ranks env rho H os qs hr.2.1 hq
          refine subst_ready ranks env (fun j => (lookup qs Prod.fst j).map Prod.snd) ?_ q p (H i q hi) ?_
          · intro j w hw
            cases hl : lookup qs Prod.fst j with
            | none => simp [hl] at hw
            | some a =>
              have e : a.2 = w := by simpa [hl] using hw
              exact e ▸ ready_args_mem hf (lookup_mem_key _ _ _ hl).1
          · simpa [inlineSymbolic,hi,hq] using hp
  theorem inlineForest_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceForestReady ranks (symbolicInput env rho) os → inlineSymbolicForest rho os = some ps →
        SourceForestReady ranks env ps ∧ ps.length = os.length
    | [],ps,_,h => by cases h; exact ⟨trivial,rfl⟩
    | o::os,ps,hr,h => by
      cases h₁ : inlineSymbolic rho o with
      | none => simp [inlineSymbolicForest,h₁] at h
      | some p =>
        cases h₂ : inlineSymbolicForest rho os with
        | none => simp [inlineSymbolicForest,h₁,h₂] at h
        | some qs =>
          have e : p::qs = ps := by simpa [inlineSymbolicForest,h₁,h₂] using h
          subst ps
          have ht := inlineForest_ready ranks env rho H os qs hr.2 h₂
          exact ⟨⟨inline_ready ranks env rho H o p hr.1 h₁,ht.1⟩,by simp [ht.2]⟩
  theorem inlineArgs_ready (ranks : Nat → Option Nat) (env : Nat → Option Tree) (rho : Nat → Option Outer)
      (H : ∀ i p, rho i = some p → SourceReady ranks env p) :
      ∀ os ps, SourceArgsReady ranks (symbolicInput env rho) os →
        inlineSymbolicArgs rho os = some ps → SourceArgsReady ranks env ps
    | [],ps,_,h => by cases h; trivial
    | (j,o)::os,ps,hr,h => by
      cases h₁ : inlineSymbolic rho o with
      | none => simp [inlineSymbolicArgs,h₁] at h
      | some p =>
        cases h₂ : inlineSymbolicArgs rho os with
        | none => simp [inlineSymbolicArgs,h₁,h₂] at h
        | some qs =>
          have e : (j,p)::qs = ps := by simpa [inlineSymbolicArgs,h₁,h₂] using h
          subst ps
          exact ⟨inline_ready ranks env rho H o p hr.1 h₁,inlineArgs_ready ranks env rho H os qs hr.2 h₂⟩
end

end P11.GroundTrees.MarkerDecoder
