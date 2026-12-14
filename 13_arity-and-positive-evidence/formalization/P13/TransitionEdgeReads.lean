import P13.TransitionTapeRows

/-! Computing a virtual edge of the diagnostic DAG never requires a
complete input row or the transition semigroup. This is the exact
roster of required source reads, with a uniform 2m+2 cell bound. -/
namespace P13.Diagnostics.Indexed.TransitionTape

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config

variable {n m b : ℕ}

def pairReads (x : Fin n × Fin n) (a : Fin m) : List (Fin n×Fin m) :=
  [(x.1,a),(x.2,a)]

def scanReads (x : Fin n×Fin n) (as : List (Fin m)) : List (Fin n×Fin m) :=
  as.flatMap (pairReads x)

theorem scanReads_length (x : Fin n×Fin n) (as : List (Fin m)) :
    (scanReads x as).length=2*as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [scanReads,pairReads] at ih ⊢
    omega

def edgeReads : Vertex (Fin n) (Fin m) b → Vertex (Fin n) (Fin m) b → List (Fin n×Fin m)
  | some none,some (some (_,s,_,_)) => pairReads s.pair s.a
  | some (some (_,t,x,_)),some (some _) => pairReads t.pair t.b++scanReads x (List.finRange m)
  | _,_ => []

theorem edgeReads_length (p z : Vertex (Fin n) (Fin m) b) :
    (edgeReads p z).length≤2*m+2 := by
  rcases p with _|(_|⟨i,t,x,f⟩) <;> rcases z with _|(_|⟨j,s,y,g⟩) <;>
    simp [edgeReads,scanReads_length,pairReads]

private theorem pairStep_eq_of_reads (d e : Fin n→Fin m→Fin n) (x : Fin n×Fin n) (a : Fin m)
    (H : ∀ u∈pairReads x a,d u.1 u.2=e u.1 u.2) : pairStep d x a=pairStep e x a := by
  apply Prod.ext
  · exact H (x.1,a) (by simp [pairReads])
  · exact H (x.2,a) (by simp [pairReads])

theorem enabled_reads (d e : Fin n→Fin m→Fin n) (p z : Vertex (Fin n) (Fin m) b)
    (H : ∀ u∈edgeReads p z,d u.1 u.2=e u.1 u.2) : enabledIndexed d p z=enabledIndexed e p z := by
  rcases p with _|(_|⟨i,t,x,f⟩) <;> rcases z with _|(_|⟨j,s,y,g⟩) <;>
    simp only [edgeReads,enabledIndexed] at H ⊢
  · rw [pairStep_eq_of_reads _ _ _ _ H]
  · have hReturn : pairStep d t.pair t.b=pairStep e t.pair t.b :=
      pairStep_eq_of_reads _ _ _ _ (fun u hu => H u (List.mem_append_left _ hu))
    have hScan (a : Fin m) : pairStep d x a=pairStep e x a :=
      pairStep_eq_of_reads _ _ _ _ (fun u hu => H u (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨a,List.mem_finRange _,hu⟩)))
    simp only [hReturn,hScan]

def ordinalReads (p z : Fin (vertexWidth n m b)) : List (Fin n×Fin m) :=
  edgeReads (vertexCodec n m b p) (vertexCodec n m b z)

theorem ordinalReads_length (p z : Fin (vertexWidth n m b)) : (ordinalReads p z).length≤2*m+2 :=
  edgeReads_length _ _

theorem ordinalEdge_reads (d e : Fin n→Fin m→Fin n) (p z : Fin (vertexWidth n m b))
    (H : ∀ u∈ordinalReads p z,d u.1 u.2=e u.1 u.2) : ordinalEdge d p z=ordinalEdge e p z :=
  enabled_reads _ _ _ _ H

def ordinalReadBits (w : ℕ) (p z : Fin (vertexWidth n m b)) : List (Fin (n*(m*w))) :=
  (ordinalReads p z).flatMap (fun u => (List.finRange w).map (address u.1 u.2))

theorem ordinalReadBits_length (w : ℕ) (p z : Fin (vertexWidth n m b)) :
    (ordinalReadBits w p z).length≤(2*m+2)*w := by
  unfold ordinalReadBits
  have parts (xs : List (Fin n×Fin m)) :
      (xs.flatMap (fun u => (List.finRange w).map (address u.1 u.2))).length=xs.length*w := by
    induction xs with
    | nil => simp
    | cons u us ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [parts]
  exact Nat.mul_le_mul_right _ (ordinalReads_length p z)

theorem ordinalEdge_readBits (h : n≤2^w) (d e : Fin n→Fin m→Fin n)
    (p z : Fin (vertexWidth n m b))
    (H : ∀ j∈ordinalReadBits w p z,raw h d j=raw h e j) :
    ordinalEdge d p z=ordinalEdge e p z := by
  apply ordinalEdge_reads
  intro u hu
  have hK (j : Fin w) : (d u.1 u.2).val.testBit j.val=(e u.1 u.2).val.testBit j.val := by
    have hj : address u.1 u.2 j∈ordinalReadBits w p z :=
      List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
    simpa only [raw_address] using H _ hj
  apply Fin.ext
  change (Fin.castLE h (d u.1 u.2)).val=(Fin.castLE h (e u.1 u.2)).val
  apply congrArg Fin.val
  apply (P11.Complexity.WorkTape.tapeCodec w).injective
  funext j
  simpa only [P11.Complexity.WorkTape.tapeCodec_bit] using hK j

end P13.Diagnostics.Indexed.TransitionTape
