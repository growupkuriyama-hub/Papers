import P13.PhysicalCounting.VirtualBlankBase
import P13.PhysicalCounting.VirtualBlankFinish
import P13.PhysicalCounting.VirtualBootLink

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

example : AllocationOK 2 2 0 0 0 0 0 := allocation_ok 2 2 0 0 0 0 0

example : downLimit 2 3 4 5 6 0=116 := by native_decide

#check @blank_virtual_base_first
#check @bounded_link_after_forced
#check @attach_source_contract

#check @composed_boot_first
