import P10.ThreeCorpus.AllCentral
import P10.ThreeTableCodes
import P10.CapPolynomial

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace P10.ThreeLower

theorem centralCatalog_polynomial (n : Nat) (h : n ∈ centralCodes) :
    PolynomialTyped (namedBinaryObserver (table n)) := by
  obtain ⟨layers,hTower⟩ := centralCatalog_tower n h
  exact hTower.polynomialTyped 2 (by decide) semigroupSignature_arity_le

theorem centralCodes_in_range (n : Nat) (hn : n ∈ centralCodes) : n<19683 := by
  obtain ⟨b,_,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  have hv := List.all_eq_true.mp b.checked r hr
  rw [CentralRow.accepts,Bool.and_eq_true] at hv
  exact of_decide_eq_true hv.1

theorem centralCodes_sorted : centralCodes.Pairwise (· < ·) := by
  have h : increasing centralCodes=true := by decide +kernel
  have hh := increasing_sorted _ h
  have he : centralCodes.map tableCode = centralCodes := by
    conv_rhs => rw [← List.map_id centralCodes]
    apply List.map_congr_left
    intro n hn
    exact Nat.mod_eq_of_lt ((centralCodes_in_range n hn).trans (by decide))
  rwa [he] at hh

theorem centralCatalog_distinct : (centralCodes.map table).Nodup := by
  have hn : centralCodes.Nodup := centralCodes_sorted.imp (fun h => Nat.ne_of_lt h)
  exact hn.map_on (fun x hx y hy h =>
    table_injective_on_range (centralCodes_in_range x hx) (centralCodes_in_range y hy) h)

theorem catalogs_disjoint : (catalogCodes lowerCatalog).Disjoint centralCodes := by
  intro n hl hr
  have h := (centralCatalog_polynomial n hr).no_conjunctiveContext 2 semigroupSignature_arity_le
  exact h (catalogCodes_sound lowerCatalog n hl)

theorem catalogs_cover (n : Nat) (hn : n<19683) :
    n ∈ catalogCodes lowerCatalog ∨ n ∈ centralCodes := by
  let both := catalogCodes lowerCatalog ++ centralCodes
  have hd : both.Nodup :=
    List.nodup_append.mpr ⟨lowerCatalog_verified.1,
      centralCodes_sorted.imp (fun h => Nat.ne_of_lt h),catalogs_disjoint⟩
  have hsub : both.toFinset ⊆ Finset.range 19683 := by
    intro m hm
    have hmem : m ∈ catalogCodes lowerCatalog ∨ m ∈ centralCodes :=
      List.mem_append.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_range.mpr (hmem.elim (catalogCodes_in_range _ m) (centralCodes_in_range m))
  have he : both.toFinset = Finset.range 19683 := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hd,Finset.card_range]
    dsimp [both]
    rw [List.length_append,lowerCatalog_verified.2.1,centralCatalog_count]
  have hh : n ∈ both.toFinset := he.symm ▸ Finset.mem_range.mpr hn
  exact List.mem_append.mp (List.mem_toFinset.mp hh)

theorem three_table_dichotomy (m : A → A → A) :
    let a := namedBinaryObserver m
    (HasConjunctiveContext a ∨ PolynomialTyped a) ∧
    (PolynomialTyped a ↔ ¬ HasConjunctiveContext a) ∧
    (PolynomialTyped a ↔ ∃ s n, SequentialTower (semigroupSignature A) s A a n) ∧
    (PolynomialTyped a ↔ PolynomialCharacteristic a (Reconstruction.output a)) ∧
    (PolynomialTyped a ↔ ∃ F, PolynomialCharacteristic a F) := by
  intro a
  have hin (h : ¬ HasConjunctiveContext a) :
      ∃ s n, SequentialTower (semigroupSignature A) s A a n := by
    obtain ⟨i,hi⟩ := table_enumerates m
    have hen : table i.val=m := hi
    rcases catalogs_cover i.val i.isLt with hl | hr
    · have hc := catalogCodes_sound lowerCatalog _ hl
      rw [hen] at hc
      exact False.elim (h hc)
    · obtain ⟨k,hk⟩ := centralCatalog_tower _ hr
      rw [hen] at hk
      exact ⟨3,k,hk⟩
  have hpoly : (∃ s n, SequentialTower (semigroupSignature A) s A a n) → PolynomialTyped a :=
    fun ⟨_,_,h⟩ => h.polynomialTyped 2 (by decide) semigroupSignature_arity_le
  have hno : PolynomialTyped a → ¬ HasConjunctiveContext a :=
    fun h => h.no_conjunctiveContext 2 semigroupSignature_arity_le
  have hyes : PolynomialTyped a → PolynomialCharacteristic a (Reconstruction.output a) :=
    fun h => h.characteristic 2 semigroupSignature_arity_le
  have hf (F) (h : PolynomialCharacteristic a F) : PolynomialTyped a :=
    hpoly (hin (h.no_conjunctiveContext 2 semigroupSignature_arity_le))
  exact ⟨or_iff_not_imp_left.mpr (fun h => hpoly (hin h)),⟨hno,fun h => hpoly (hin h)⟩,
    ⟨fun h => hin (hno h),hpoly⟩,⟨hyes,hf _⟩,⟨fun h => ⟨_,hyes h⟩,fun ⟨F,h⟩ => hf F h⟩⟩

end P10.ThreeLower
