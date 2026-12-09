-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.Percolation.RomikConjectureOneThree

theorem wishpool_solution : wishpool_target_prop := by
  intro R hR k hk
  have samePfaffian (m : ℕ) (x : ℚ) :
      AkyaziZavadskiRomik.pfaffian (AkyaziZavadskiRomik.cylinderMatrix m x) =
        D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation.pfaffian
          (RomikRational.cylinderMatrix m x) := rfl
  have hSource (m N : ℕ) (hm : 1 ≤ m) (hN : m < N) :
      RatFunc.eval (RingHom.id ℚ) (N : ℚ) (R m) =
        D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation.pfaffian
          (RomikRational.cylinderMatrix m (N : ℚ)) :=
    (hR m N hm hN).trans (samePfaffian m (N : ℚ))
  obtain ⟨_, _, _, _, hCurrent, hPrevious⟩ :=
    RomikRational.source_rationalCylinder_boundary R hSource k hk
  exact hCurrent.trans hPrevious.symm
