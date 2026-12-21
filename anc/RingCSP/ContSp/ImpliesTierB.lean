module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpecSpace2

/-- **F7.** The tier-B space statements imply the time statements. -/
theorem impliesTierB : ImpliesTierB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- thm:setcover
    rintro ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩
    refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
      fun I k hWF h2 h1 hk hset => ?_⟩
    obtain ⟨o, ho, hT⟩ := h I k hWF h2 h1 hk hset
    exact ⟨o, ho, hT.1⟩
  · -- thm:tsp
    rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩ := h1
      refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
        fun G hG hG2 => ?_⟩
      obtain ⟨o, ho, hT⟩ := h G hG hG2
      exact ⟨o, ho, hT.1⟩
    · intro a
      obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩ := h2 a
      refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
        fun G hG hG2 hA => ?_⟩
      exact (h G hG hG2 hA).1
  · -- thm:subset-cycles
    rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩ := h1
      refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
        fun I hWF => ?_⟩
      obtain ⟨o, ho, hT⟩ := h I hWF
      exact ⟨o, ho, hT.1⟩
    · obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩ := h2
      refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
        fun I hWF => ?_⟩
      obtain ⟨o, ho, hT⟩ := h I hWF
      exact ⟨o, ho, hT.1⟩
    · obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩ := h3
      refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
        fun b I hWF => ?_⟩
      obtain ⟨o, ho, hT⟩ := h b I hWF
      exact ⟨o, ho, hT.1⟩
  · -- cor:chromatic
    rintro ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, h⟩
    refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
      fun G hG => (h G hG).1⟩
  · -- cor:value
    rintro ⟨c₀, hc₀, h⟩
    refine ⟨c₀, hc₀, fun r hr d hd => ?_⟩
    obtain ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj, H⟩ := h r hr d hd
    refine ⟨Γ, hI, hF, hD, hN, M, enc, c, e, hinj,
      fun hh I h1 hWF hdom hC => ?_⟩
    obtain ⟨b, hb, hT⟩ := H hh I h1 hWF hdom hC
    exact ⟨b, hb, hT.1⟩
  · -- cor:rates(a)
    rintro ⟨c₀, d, hc₀, h⟩
    refine ⟨c₀, d, hc₀, fun k hk => ?_⟩
    obtain ⟨Γ, hI, hF, hD, hN, M, out, c, hinj, H⟩ := h k hk
    exact ⟨Γ, hI, hF, hD, hN, M, out, c, hinj, fun F hF' => (H F hF').1⟩

end RingCSP.ContSp
