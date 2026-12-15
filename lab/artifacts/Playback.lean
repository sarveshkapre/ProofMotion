import MotionLab.Raster
open MotionLab.Raster
namespace Playback
set_option maxHeartbeats 3000000
def eps : Rat := 3
def before : List Window := [
  ⟨4,65,126,187,(21667/100 : Rat),(18699/50 : Rat),(16194/25 : Rat),(80787/100 : Rat)⟩,
  ⟨196,241,286,331,(80787/100 : Rat),(71977/100 : Rat),(1137/2 : Rat),(47707/100 : Rat)⟩,
  ⟨340,385,430,475,(11916/25 : Rat),(14144/25 : Rat),(3583/5 : Rat),(80787/100 : Rat)⟩,
  ⟨484,517,550,583,(80801/100 : Rat),(18951/25 : Rat),(16881/25 : Rat),(31153/50 : Rat)⟩,
  ⟨592,625,658,691,(62261/100 : Rat),(3363/5 : Rat),(75579/100 : Rat),(80793/100 : Rat)⟩,
  ⟨700,724,748,772,(80801/100 : Rat),(77993/100 : Rat),(18366/25 : Rat),(35263/50 : Rat)⟩]
def after : List Window := [
  ⟨4,65,126,187,(21601/100 : Rat),(14199/50 : Rat),(47187/100 : Rat),(77877/100 : Rat)⟩,
  ⟨196,241,286,331,(79077/100 : Rat),(15532/25 : Rat),(25801/50 : Rat),(47629/100 : Rat)⟩,
  ⟨340,385,430,475,(23801/50 : Rat),(51461/100 : Rat),(30899/50 : Rat),(39303/50 : Rat)⟩,
  ⟨484,517,550,583,(19889/25 : Rat),(35153/50 : Rat),(64507/100 : Rat),(31103/50 : Rat)⟩,
  ⟨592,625,658,691,(15551/25 : Rat),(12877/20 : Rat),(35003/50 : Rat),(7919/10 : Rat)⟩,
  ⟨700,724,748,772,(39953/50 : Rat),(37453/50 : Rat),(17943/25 : Rat),(35201/50 : Rat)⟩]
theorem count : before.length = 6 ∧ after.length = 6 := by decide +kernel
theorem original : ∀ p ∈ before, p.spaced ∧ ¬ p.canFit eps := reject (by decide +kernel)
theorem corrected : ∀ p ∈ after, p.spaced ∧ p.canFit eps := accept (by decide +kernel)
#print axioms count
#print axioms original
#print axioms corrected
#print axioms MotionLab.Raster.minimax
#print axioms MotionLab.Raster.projected
end Playback
