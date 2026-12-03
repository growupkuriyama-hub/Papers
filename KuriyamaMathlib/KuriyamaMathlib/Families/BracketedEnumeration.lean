import KuriyamaMathlib.Families.BracketedDoubling

/-! Finite enumeration and exact length bounds for the five-letter family.
This is independent of CFG presentation and of the lower-bound proof. -/
namespace KuriyamaMathlib.BracketedDoubling
open Letter

def words : Nat → Finset (Word Letter)
  | 0 => {[Letter.leaf]}
  | n + 1 =>
    ((words n).image (fun w => [unaryOpen] ++ w ++ [unaryClose])) ∪
    (((words n).product (words n)).image
      (fun p => [binaryOpen] ++ p.1 ++ p.2 ++ [binaryClose]))

theorem mem_words_iff (n : Nat) (w : Word Letter) :
    w ∈ words n ↔ w ∈ fullLanguage n := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro hw
      have he : w = [Letter.leaf] := by simpa [words] using hw
      exact ⟨Tree.leaf, he.symm⟩
    · rintro ⟨t, rfl⟩
      cases t
      simp [words, Tree.serialize]
  | succ n ih =>
    constructor
    · intro hw
      simp only [words, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨x, hx, rfl⟩ | ⟨⟨x,y⟩, hxy, rfl⟩
      · obtain ⟨t, rfl⟩ := (ih x).mp hx
        exact ⟨Tree.unary t, rfl⟩
      · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        obtain ⟨l, rfl⟩ := (ih x).mp hx
        obtain ⟨r, rfl⟩ := (ih y).mp hy
        exact ⟨Tree.binary l r, rfl⟩
    · rintro ⟨t, rfl⟩
      cases t with
      | unary t =>
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨t.serialize, (ih _).mpr ⟨t,rfl⟩, rfl⟩
      | binary l r =>
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(l.serialize,r.serialize),
          Finset.mem_product.mpr ⟨(ih _).mpr ⟨l,rfl⟩, (ih _).mpr ⟨r,rfl⟩⟩, rfl⟩

theorem fullLanguage_finite (n : Nat) : (fullLanguage n).Finite := by
  have he : fullLanguage n = (↑(words n) : Set (Word Letter)) := by
    ext w
    exact (mem_words_iff n w).symm
  rw [he]
  exact Finset.finite_toSet _

theorem deletedLanguage_finite (n : Nat) : (deletedLanguage n).Finite :=
  (fullLanguage_finite n).subset (fun _ hw => hw.1)

theorem Tree.length_lower {n : Nat} (t : Tree n) :
    2 * n + 1 ≤ t.serialize.length := by
  induction t with
  | leaf => rfl
  | unary t ih =>
    simp only [Tree.serialize, List.length_append, List.length_singleton]
    omega
  | binary l r ihl ihr =>
    simp only [Tree.serialize, List.length_append, List.length_singleton]
    omega

theorem Tree.length_upper {n : Nat} (t : Tree n) :
    t.serialize.length + 2 ≤ 3 * 2 ^ n := by
  induction t with
  | leaf => rfl
  | @unary n t ih =>
    have hmin : 2 * n + 1 ≤ t.serialize.length := t.length_lower
    simp only [Tree.serialize, List.length_append, List.length_singleton, pow_succ]
    omega
  | binary l r ihl ihr =>
    simp only [Tree.serialize, List.length_append, List.length_singleton, pow_succ]
    omega

end KuriyamaMathlib.BracketedDoubling
