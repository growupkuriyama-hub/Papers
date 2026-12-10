import KuriyamaMathlib.Families.WeakFCPImbalanceInterface
import KuriyamaMathlib.Families.WeakFCPDoubleSpine
import KuriyamaMathlib.Families.WeakFCPMirrorLoop
import KuriyamaMathlib.CFG.NestedPumping

/-! Connect the generic consecutive-block spine theorem to the
specific KY mirror word. Keep the extracted reaching contexts,
positive pure loops, and the actual dollar-containing inner yield. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem mirror_loop_matching_of_reach {N : Type*}
    (R : MixedRules N Letter) (I : Set N)
    (hL : grammarLanguage R I = Lprime)
    (A : N) (p q l r x y : Word Letter)
    (outer : ReachingContext R I A p q)
    (loop : LocalContext R A A l r)
    (hyield : x++[dollar]++y ∈ LeastClosedLanguage R A)
    (hu : p++l++x ∈ V) (hv : y++r++q ∈ V0)
    (s : Letter) (hs : s=a ∨ s=b) (hpure : PureWord s l) :
    r=l := by
  obtain ⟨hpl,hx⟩ := V_parts hu
  obtain ⟨hp,hl⟩ := V_parts hpl
  obtain ⟨hyr,hq⟩ := V0_parts hv
  obtain ⟨hy,hr⟩ := V0_parts hyr
  have h0 := reaching_context_sound R I _ (leastClosed_spp R I) outer _ hyield
  have h1 := reaching_context_sound R I _ (leastClosed_spp R I) outer _
    (localContext_plug R loop hyield)
  rw [hL] at h0 h1
  exact mirror_loop_matching p l x y r q hp hl hx hy hr hq
    (by simpa only [List.append_assoc] using h0)
    (by simpa only [List.append_assoc] using h1) s hs hpure

theorem ky_mirror_input (n : Nat) :
    ∃ u∈V, ∃ z∈V0,
      u = powWord a n ++ (powWord b n ++ ([hash] ++ powWord a n)) ∧
      u++[dollar]++z ∈ Lprime := by
  let u := powWord a n ++ (powWord b n ++ ([hash] ++ powWord a n))
  have hu : u∈V :=
    V_append _ _ (V0_subset_V (powWord_V0 a (Or.inl rfl) n))
      (V_append _ _ (V0_subset_V (powWord_V0 b (Or.inr rfl) n))
        (V_append _ _ (by simp [V]) (V0_subset_V (powWord_V0 a (Or.inl rfl) n))))
  refine ⟨u,hu,(eraseHash u).reverse,eraseHash_reverse_V0 hu,rfl,?_⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u,hu,rfl⟩)))

/-- Two independent loops followed by a context whose left side
crosses the hash. No assumption about the right subtree shape
is made: equality of loop halves is obtained from mirror membership. -/
def KYLoopWitness {N : Type*} (R : MixedRules N Letter) (I : Set N) : Prop :=
  ∃ (A B D : N) (p q l r s t u v g h x y : Word Letter),
    ReachingContext R I A p q ∧ LocalContext R A A l r ∧
    LocalContext R A B s t ∧ LocalContext R B B u v ∧
    LocalContext R B D g h ∧
    PureWord a p ∧ PureWord a l ∧ l ≠ [] ∧ r=l ∧
    (∃ i j : Nat, s=powWord a i++powWord b j) ∧
    PureWord b u ∧ u ≠ [] ∧ v=u ∧
    (∃ i j : Nat, g=powWord b i++([hash]++powWord a j)) ∧
    q∈V0 ∧ t∈V0 ∧ h∈V0 ∧
    x∈V ∧ y∈V0 ∧ x++[dollar]++y∈LeastClosedLanguage R D

theorem ky_loop_witness {N : Type*} [Fintype N]
    (R : MixedRules N Letter) (I : Set N)
    (hL : grammarLanguage R I = Lprime)
    (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ) :
    KYLoopWitness R I := by
  let cap := 2*(ρ*(max ρ 1)^(Fintype.card N))
  let n := (Fintype.card N+1)*cap+cap+1
  have hn : (Fintype.card N+1)*cap<n := by dsimp [n]; omega
  have hk : (Fintype.card N+1)*cap+cap<n := by dsimp [n]; omega
  have hcap : cap<n := by dsimp [n]; omega
  obtain ⟨w,hw,z,hz,he,hword⟩ := ky_mirror_input n
  obtain ⟨S,hS,spine⟩ := mirror_word_ab_spine R I hL ρ hρ w z hw hz hword
  rw [he] at spine hw
  obtain ⟨A,p,q,l,r,rem,yA,E,lost,qE,yE,ho,hl,hlpos,hp,hlpure,
    hrem,hlost,hAE,hsecond,hu,hv,hy⟩ :=
    two_pure_prefix_spine_pumps R I dollar a b mirrorABWeight
      mirrorABWeight_a mirrorABWeight_b cap S n n ([hash]++powWord a n)
      z hS spine hn hk
  obtain ⟨B,pB,qB,u,v,xB,yB,hEB,hloopB,hupos,hpB,hupure,hspineB,
    ⟨remB,hremB,hxB⟩,huB,hvB⟩ := hsecond
  obtain ⟨D,lostA,qD,yD,hlostA,_,hBD,hspineD,hyD⟩ :=
    bounded_spine_drop_prefix R dollar a mirrorABWeight mirrorABWeight_a cap
      hspineB (powWord b remB++[hash]) [] n
      (by simpa only [powWord,List.append_assoc,List.append_nil] using hxB) hcap
  let s := powWord a rem++powWord b lost++pB
  let t := qB++qE
  have hAB : LocalContext R A B s t := by
    exact reachingContext_compose R {A} hAE hEB
  have hleftA : p++l++(powWord a rem++(powWord b n++([hash]++powWord a n)))∈V := by
    have he' : powWord a n++(powWord b n++([hash]++powWord a n)) =
        p++l++(powWord a rem++(powWord b n++([hash]++powWord a n))) := hu
    exact he' ▸ hw
  have hrightA : yA++r++q∈V0 := hv ▸ hz
  have hinnerB : xB++[dollar]++yB∈LeastClosedLanguage R B := hspineB.spine.yield
  have hinnerE := localContext_plug R hEB (localContext_plug R hloopB hinnerB)
  have hinnerA := localContext_plug R hAE hinnerE
  have hxE : powWord b (n-lost)++([hash]++powWord a n)=pB++u++xB := huB
  have hsplit : powWord b n = powWord b lost++powWord b (n-lost) := by
    unfold powWord
    rw [← List.replicate_add]
    congr 1
    omega
  have hX :
      powWord a rem++(powWord b n++([hash]++powWord a n)) =
        (powWord a rem++powWord b lost)++(pB++u++xB) := by
    rw [hsplit]
    calc
      _ = (powWord a rem++powWord b lost)++
          (powWord b (n-lost)++([hash]++powWord a n)) := by
        simp only [List.append_assoc]
      _ = _ := by rw [hxE]
  have hAword :
      (powWord a rem++(powWord b n++([hash]++powWord a n)))++[dollar]++yA
        ∈ LeastClosedLanguage R A := by
    rw [hX,hy,hvB]
    simpa only [powWord,List.append_assoc] using hinnerA
  have hrmatch := mirror_loop_matching_of_reach R I hL A p q l r
    _ yA ho hl hAword hleftA hrightA a (Or.inl rfl) hlpure
  have hreachB := reachingContext_compose R I ho
    (reachingContext_compose R {A} hl hAB)
  have hleftB : ((p++l)++s)++u++xB∈V := by
    have hh := hleftA
    rw [hX] at hh
    simpa only [s,List.append_assoc] using hh
  have hrightB : yB++v++(t++r++q)∈V0 := by
    have hh := hrightA
    rw [hy,hvB] at hh
    simpa only [t,List.append_assoc] using hh
  have hvmatch := mirror_loop_matching_of_reach R I hL B
    ((p++l)++s) (t++r++q) u v xB yB
    (by simpa only [List.append_assoc] using hreachB) hloopB
    hinnerB hleftB hrightB b (Or.inr rfl) hupure
  obtain ⟨_,hq⟩ := V0_parts hrightA
  obtain ⟨_,htrq⟩ := V0_parts hrightB
  have ht : t∈V0 := (V0_parts (V0_parts htrq).1).1
  have hDy : yD++qD∈V0 := by
    rw [← hyD]
    exact (V0_parts (V0_parts hrightB).1).1
  obtain ⟨hyD0,hqD0⟩ := V0_parts hDy
  have hxD : powWord a (n-lostA)++[] ∈ V :=
    V_append _ _ (V0_subset_V (powWord_V0 a (Or.inl rfl) _)) (by simp [V])
  have hlne : l≠[] := by intro he; simp [he] at hlpos
  have hune : u≠[] := by intro he; simp [he] at hupos
  have hsform : ∃ i j : Nat, s=powWord a i++powWord b j := by
    refine ⟨rem,lost+pB.length,?_⟩
    have hpB' := spine_pure_eq_replicate b pB hpB
    calc
      s = powWord a rem++powWord b lost++List.replicate pB.length b :=
        congrArg (fun w => powWord a rem++powWord b lost++w) hpB'
      _ = powWord a rem++powWord b (lost+pB.length) := by
        simp only [powWord,List.replicate_add,List.append_assoc]
  refine ⟨A,B,D,p,q,l,r,s,t,u,v,
    (powWord b remB++[hash])++powWord a lostA,qD,
    powWord a (n-lostA)++[],yD,ho,hl,hAB,hloopB,hBD,
    hp,hlpure,hlne,hrmatch,hsform,hupure,hune,hvmatch,?_,
    hq,ht,hqD0,hxD,hyD0,hspineD.spine.yield⟩
  exact ⟨remB,lostA,by simp only [List.append_assoc]⟩

end KuriyamaMathlib.WeakFCPWitness
