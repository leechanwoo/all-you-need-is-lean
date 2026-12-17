namespace AllYouNeedIsLean

/-- If decoding recovers every input, encoding never identifies distinct inputs. -/
theorem encode_injective {Source Target : Type}
    (encode : Source → Target) (decode : Target → Option Source)
    (roundtrip : ∀ x, decode (encode x) = some x)
    {x y : Source} (h : encode x = encode y) : x = y := by
  have decoded := congrArg decode h
  rw [roundtrip, roundtrip] at decoded
  exact Option.some.inj decoded

end AllYouNeedIsLean
