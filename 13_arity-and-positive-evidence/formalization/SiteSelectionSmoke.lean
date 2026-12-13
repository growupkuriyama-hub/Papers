import P13.PaddedSiteSelection
import P13.SiteReplay

open P13.OneHole

-- Four letters per copy, neither boundary aligned.
example : siteLo 4 13=8 ∧ siteHi 4 31=36 := by decide
example : siteHi 4 31≤siteLo 4 47 :=
  sites_disjoint_of_buffer (b:=4) (i:=47) (e:=31) (by decide) (by decide)

example : alternate ([0,4,8,12,16] : List ℕ)=[0,8,16] := by decide

example : ([0,8,16] : List ℕ).Pairwise (fun i j => i+4+4≤j) := by
  exact alternate_has_buffer ([0,4,8,12,16] : List ℕ) id (·+4) 4
    (by decide) (by simp)
