import PEqualNP.Research.L_meta_8101.L_meta_8101_RX611Value
namespace Cached8101.RX611Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules34 (D : Diagram true true) : Input34 (value D) := by
  classical
  exact {
    c4016 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {3,4} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4018 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {3,6} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4019 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {3,7} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4020 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {4,5} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4021 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {4,6} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4025 := cutPNNNN (fun h0 h1 h2 h3 h4 => PeerSix.capacityCut {6,7} (D.aligned 8 h0) (by decide) (by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨Finset.mem_inter.mpr ⟨h1,h3⟩,Finset.mem_inter.mpr ⟨h2,h4⟩⟩))
    c4026 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4027 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4028 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4029 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4030 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4031 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4032 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
    c4033 := cutNNP (fun h0 h1 h2 => h2 (h0 h1))
  }

end Cached8101.RX611Trace
