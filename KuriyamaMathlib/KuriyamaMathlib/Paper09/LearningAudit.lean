import KuriyamaMathlib.Learning.Reconstruction
import KuriyamaMathlib.Learning.PrimalDataBound

/-! Audit the sample-factor combinatorics and reconstruction/primal
data consequences separately from the later algorithmic convergence layer. -/
#print axioms KuriyamaMathlib.sampleFactors_spec
#print axioms KuriyamaMathlib.sampleFactors_card
#print axioms KuriyamaMathlib.rec_kernel_spp
#print axioms KuriyamaMathlib.BracketedDoubling.rec_data_lower_bound
#print axioms KuriyamaMathlib.small_kernel_labels_card
#print axioms KuriyamaMathlib.homogeneous_kernel_injective
#print axioms KuriyamaMathlib.BracketedDoubling.primal_data_lower_bound
