import P13.AppendixLGWidths
import P13.AppendixSimpleRoutes
import P13.AppendixContextEvidence

open P11.FixedTyping P13.AppendixLG P13.AppendixForest.Forest

example : prependBranch 7 ([] : List (List Nat)) = [[7]] := by decide
example : prependBranch 7 [[3],[4,5]] = [[7,3],[7,4,5]] := by decide

#check exists_optimal
#check leaves_certificate
#check heavyPath_nodup
#check short_typed_yield
#check normalized_rep
#check bunf_typed_thickness
#check Route.expense_le
#check ContextData.characteristic
