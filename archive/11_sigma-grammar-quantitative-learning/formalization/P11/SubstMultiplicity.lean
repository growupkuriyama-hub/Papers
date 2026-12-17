import P11.FlattenLabels

namespace P11.GroundTrees.MarkerDecoder

def callCount (o : Outer) : Nat := (sourceInfo o).calls.length

def argumentCount (os : List (Nat × Outer)) : Nat := (sourceArgsInfo os).calls.length

def fillCount (rho : Nat → Option Outer) (js : List Nat) : Nat :=
  (js.map fun i => (rho i).elim 0 callCount).sum

@[simp] theorem fillCount_append (rho : Nat → Option Outer) (js ks : List Nat) :
    fillCount rho (js ++ ks) = fillCount rho js + fillCount rho ks := by
  simp [fillCount]

mutual
  theorem subst_callCount (rho : Nat → Option Outer) :
      ∀ o p, substOuter rho o = some p →
        callCount p = callCount o + fillCount rho (sourceInfo o).params
    | .param i,p,h => by simp [substOuter] at h; simp [callCount,sourceInfo,fillCount,h]
    | .term f os,p,h => by
      cases hs : substOuterForest rho os with
      | none => simp [substOuter,hs] at h
      | some ps =>
        have e : Outer.term f ps = p := by simpa [substOuter,hs] using h
        subst p
        exact substForest_callCount rho os ps hs
    | .call i os,p,h => by
      cases hs : substOuterArgs rho os with
      | none => simp [substOuter,hs] at h
      | some ps =>
        have e : Outer.call i ps = p := by simpa [substOuter,hs] using h
        subst p
        simp only [callCount,sourceInfo,List.length_cons]
        have eq := substArgs_callCount rho os ps hs
        unfold argumentCount at eq
        omega
  theorem substForest_callCount (rho : Nat → Option Outer) :
      ∀ os ps, substOuterForest rho os = some ps →
        (sourceForestInfo ps).calls.length =
          (sourceForestInfo os).calls.length + fillCount rho (sourceForestInfo os).params
    | [],_,h => by cases h; rfl
    | o::os,ps,h => by
      cases h₁ : substOuter rho o with
      | none => simp [substOuterForest,h₁] at h
      | some p =>
        cases h₂ : substOuterForest rho os with
        | none => simp [substOuterForest,h₁,h₂] at h
        | some ts =>
          have e : p::ts = ps := by simpa [substOuterForest,h₁,h₂] using h
          subst ps
          have a := subst_callCount rho o p h₁
          have b := substForest_callCount rho os ts h₂
          unfold callCount at a
          simp only [sourceForestInfo,joinInfo,List.length_append,fillCount_append]
          omega
  theorem substArgs_callCount (rho : Nat → Option Outer) :
      ∀ os ps, substOuterArgs rho os = some ps →
        argumentCount ps = argumentCount os + fillCount rho (sourceArgsInfo os).params
    | [],_,h => by cases h; rfl
    | (i,o)::os,ps,h => by
      cases h₁ : substOuter rho o with
      | none => simp [substOuterArgs,h₁] at h
      | some p =>
        cases h₂ : substOuterArgs rho os with
        | none => simp [substOuterArgs,h₁,h₂] at h
        | some ts =>
          have e : (i,p)::ts = ps := by simpa [substOuterArgs,h₁,h₂] using h
          subst ps
          have a := subst_callCount rho o p h₁
          have b := substArgs_callCount rho os ts h₂
          unfold callCount at a
          unfold argumentCount at b ⊢
          simp only [sourceArgsInfo,joinInfo,List.length_append,fillCount_append]
          omega
end

theorem fillCount_perm (rho : Nat → Option Outer) {is js : List Nat} (h : is.Perm js) :
    fillCount rho is = fillCount rho js := (h.map _).sum_eq

private theorem countFromKeys {as : List (Nat × Outer)}
    (H : (as.map Prod.fst).Nodup) : ∀ bs, bs ⊆ as →
    fillCount (fun j => (lookup as Prod.fst j).map Prod.snd) (bs.map Prod.fst) =
      argumentCount bs
  | [],_ => rfl
  | a::bs,h => by
    have ha := lookup_exact H (h List.mem_cons_self)
    have hb := countFromKeys H bs (fun x hx => h (List.mem_cons_of_mem _ hx))
    simp [fillCount,ha] at hb ⊢
    unfold argumentCount at hb
    simp [argumentCount,sourceArgsInfo,joinInfo,callCount,hb]

theorem subst_uses_each_arg {as : List (Nat × Outer)} {o p : Outer}
    (keys : (as.map Prod.fst).Perm (List.range as.length))
    (params : (sourceInfo o).params.Perm (List.range as.length))
    (hp : substOuter (fun j => (lookup as Prod.fst j).map Prod.snd) o = some p) :
    callCount p = callCount o + argumentCount as := by
  rw [subst_callCount _ o p hp,fillCount_perm _ (params.trans keys.symm),
    countFromKeys (keys.nodup_iff.mpr (List.nodup_range)) as (fun _ h => h)]

end P11.GroundTrees.MarkerDecoder
