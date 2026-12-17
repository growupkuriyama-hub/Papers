import P10.ThreeLowerCatalog
import P10.ThreeCorpus.Rows00
import P10.ThreeCorpus.Rows04
import P10.ThreeCorpus.Rows08
import P10.ThreeCorpus.Rows12
import P10.ThreeCorpus.Rows16
import P10.ThreeCorpus.Rows20
import P10.ThreeCorpus.Rows24
import P10.ThreeCorpus.Rows28
import P10.ThreeCorpus.Rows32
import P10.ThreeCorpus.Rows36
import P10.ThreeCorpus.Rows40
import P10.ThreeCorpus.Rows44
import P10.ThreeCorpus.Rows48
import P10.ThreeCorpus.Rows52
import P10.ThreeCorpus.Rows56
import P10.ThreeCorpus.Rows60
import P10.ThreeCorpus.Rows64
import P10.ThreeCorpus.Rows68
import P10.ThreeCorpus.Rows72
import P10.ThreeCorpus.Rows76

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace P10.ThreeLower

def lowerCatalog : List Batch := [batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7, batch8, batch9, batch10, batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19, batch20, batch21, batch22, batch23, batch24, batch25, batch26, batch27, batch28, batch29, batch30, batch31, batch32, batch33, batch34, batch35, batch36, batch37, batch38, batch39, batch40, batch41, batch42, batch43, batch44, batch45, batch46, batch47, batch48, batch49, batch50, batch51, batch52, batch53, batch54, batch55, batch56, batch57, batch58, batch59, batch60, batch61, batch62, batch63, batch64, batch65, batch66, batch67, batch68, batch69, batch70, batch71, batch72, batch73, batch74, batch75, batch76]


theorem lowerCatalog_windows : lowerCatalog.Pairwise (fun a b => a.hi ≤ b.lo) := by decide +kernel

theorem lowerCatalog_counts :
    (lowerCatalog.map Batch.absolute).sum = 18582 ∧
    (lowerCatalog.map Batch.relative).sum = 24 := by decide +kernel

theorem lowerCatalog_verified :
    (catalogCodes lowerCatalog).Nodup ∧
    (catalogCodes lowerCatalog).length = 18606 ∧
      ∀ code ∈ catalogCodes lowerCatalog, HasConjunctiveContext (namedBinaryObserver (table code)) := by
  refine ⟨catalogCodes_nodup _ lowerCatalog_windows,?_,catalogCodes_sound _⟩
  rw [catalogCodes_total,lowerCatalog_counts.1,lowerCatalog_counts.2]

theorem lowerCatalog_absolute (b : Batch) (r : Nat) (h : r ∈ b.rows) (hP : supportCode r = 7) :
    HasAbsolute (table (tableCode r)) := accepts_absolute (b.accepts_of_mem h) hP

end P10.ThreeLower
