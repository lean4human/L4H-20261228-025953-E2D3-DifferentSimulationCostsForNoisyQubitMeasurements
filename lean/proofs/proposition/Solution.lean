import Target
import QubitSpin
import QubitExclusion

theorem wishpool_solution : wishpool_target_prop :=
  ⟨Geometry.r0, 5, by norm_num [Geometry.r0], Geometry.threshold.2.2.2,
    by decide, Geometry.spin_realized, Geometry.impossible⟩
