import KuriyamaMathlib.Families.WeakFCPPositiveS23Sound
import KuriyamaMathlib.Families.WeakFCPPositiveS45
import KuriyamaMathlib.Families.WeakFCPPositiveMirror

/-! Assemble all twelve exact yields into the actual grammar
language, not just the intended union of language definitions. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open PositiveNT

theorem positive_exact_yield (A : PositiveNT) :
    LeastClosedLanguage positiveRules A=positiveYield A := by
  cases A with
  | S1 => exact positive_S1_yield
  | Q => exact positive_Q_yield
  | F => exact positive_F_yield
  | H => exact positive_H_yield
  | E => exact positive_E_yield
  | C => exact positive_C_yield
  | J => exact positive_J_yield
  | S2 => exact positive_S2_yield
  | S3 => exact positive_S3_yield
  | T => exact positive_T_yield
  | U => exact positive_U_yield
  | S45 => exact positive_S45_yield

theorem positive_grammar_language :
    grammarLanguage positiveRules positiveInitial=Lplus := by
  rw [← positiveYield_initial]
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [positive_exact_yield A] at hw
    exact Set.mem_iUnion.mpr ⟨A,Set.mem_iUnion.mpr ⟨hA,hw⟩⟩
  · intro hw
    obtain ⟨A,hA⟩ := Set.mem_iUnion.mp hw
    obtain ⟨hI,hy⟩ := Set.mem_iUnion.mp hA
    exact ⟨A,hI,by rw [positive_exact_yield A]; exact hy⟩

end KuriyamaMathlib.WeakFCPWitness
