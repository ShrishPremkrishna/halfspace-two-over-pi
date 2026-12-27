import Half.TestGeometryInt
import Half.TestCancelInt

/-! # From a light certificate to stability for arbitrary signed blocks -/
namespace Halfspace.Two.Test

structure LightCert where
  plan : LightPlan
  scalar : Scalar
  geom : GeometryPlan
  pair : ℤ
  many : ℤ
  merge : MergePlan

def lightCheck (G : Groups) (c : LightCert) (f g s : ShiftSpec) : Bool :=
  let A := aggregate G
  lightGuard G c.plan && scalarGuard c.plan c.scalar &&
    geometryGuard A c.geom && bandGuard c.geom c.plan c.scalar &&
    switchGuard c.plan c.scalar f g &&
    fitGuard A f c.pair c.many && fitGuard A g c.pair c.many &&
    cancelGuard c.merge.mass s c.plan.t c.scalar.cancel && allMerges G c.merge s

theorem checked_light {n : ℕ} {k : Fin n → ℤ} {G : Groups} {c : LightCert} {f g s : ShiftSpec}
    (hw : Matches (fun i => (k i).natAbs) G) (hf : TableEntry f) (hg : TableEntry g)
    (hs : TableEntry s) (h : lightCheck G c f g s = true) : Stable k 0.70 := by
  simp only [lightCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,ha⟩,hd⟩,hb⟩,hw'⟩,h₁⟩,h₂⟩,hc⟩,hm⟩ := h
  obtain ⟨hδ,hη⟩ := band_valid hb
  obtain ⟨hn,hp,hu,hz,hz',hj,hj'⟩ := switch_valid hw'
  have he := even_block (hw.total.trans (of_decide_eq_true hl).1)
  have hr := original_rep hw
  exact light_row hw hl ha (f := f) (g := g) (s := micro c.geom.S) (R := micro c.geom.R)
    ⟨geometry_valid hr hd,hδ,hη,hn,hp,hf,hg,(fit_valid hr h₁).2,(fit_valid hr h₂).2,
      hu,hz,hz',hj,hj',fun _ q => all_cancel hw he hs hc hm q⟩

end Halfspace.Two.Test
