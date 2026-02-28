::  Feistel PRP
::
::  This library implements a Feistel pseudorandom permutation over a
::  fixed-width block, such as 128 bits.
::
::  A Feistel construction divides the block into two equal halves and
::  applies a sequence of rounds in which the right half becomes the new
::  left half, and the new right half is formed by XORing the previous left
::  half with the output of a deterministic round function applied to the
::  previous right half and the round index.
::
::  After a sufficient number of rounds, the overall transformation is a
::  bijection over the block space, meaning it is perfectly invertible and
::  introduces no collisions. When the round function behaves like a
::  cryptographic pseudorandom function and enough rounds are used, the
::  resulting permutation is indistinguishable from a random permutation
::  over the fixed-size domain.
::
::  Must be initialized with +abed, then +en to encode & +de to decode.
::
::  Block size must be divisible by 2 and at least 2 bits
::
|_  $:  size=[=bloq =step]
        half=[=bloq =step]
        half-bytes=@ud
        rounds=@
        tweak=*
    ==
::  +abed: initialize feistel core
::    .bite:    block size
::    .rounds:  number of rounds (higher is more pseudo-random)
::    .tweak:   domain separator and/or protocol version, any noun 
::
++  abed
  |=  [=bite rounds=@ tweak=*]
  =/  size=[=bloq =step]
    ?^(bite bite [bite *step])
  =/  half=[=bloq =step]
    ?@  bite
      ?:  =(0 bite)
        ~_('feistel: minimum block size 2 bits' !!)
      [(dec bite) *step]
    ?:  (gth 2 (mul (pow 2 bloq.bite) step.bite))
      ~_('feistel: minimum block size 2 bits' !!)
    ?.  =(0 (mod (mul (pow 2 bloq.bite) step.bite) 2))
      ~_('feistel: block size must be equal number of bits' !!)
    ?:  =(0 bloq.bite)
      [bloq.bite (div step.bite 2)]
    [(dec bloq.bite) step.bite]
  =/  bytes=@ud
    =/  d=(pair @ @)
      (dvr (mul (pow 2 bloq.half) step.half) 8)
    ?:(=(0 q.d) p.d +(p.d))
  %=  ..abed
    size        size
    half        half
    half-bytes  bytes
    rounds      rounds
    tweak       tweak
  ==
::  +en: encode block
::
++  en
  |=  x=@
  ?.  (fits x)
    ~_('feistel: block larger than block size' !!)
  =/  [l=@ r=@]  (split x)
  =|  i=@ud
  |-  ^-  @
  ?:  =(i rounds)  (join l r)
  $(i +(i), l r, r (mix l (f i r)))
::  +de: decode block
::
++  de
  |=  x=@
  ?.  (fits x)
    ~_('feistel: block larger than block size' !!)
  =/  [l=@ r=@]  (split x)
  =/  i=@ud  rounds
  |-  ^-  @
  ?:  =(i 0)
    (join l r)
  =/  j  (dec i)
  $(i j, l (mix r (f j l)), r l)
::  +slit: split block in half (internal)
::
++  split
  |=  x=@
  ^-  [l=@ r=@]
  :-  (cut bloq.half [step.half step.half] x)
  (end half x)
:: +join: join two block halves (internal)
::
++  join
  |=  [l=@ r=@]
  (rep half r l ~)
:: +f: round function (internal)
::
++  f
  |=  [rnd=@ud r=@]
  (end half (shay half-bytes (jam [r rnd tweak])))
:: +fits: make sure block fits in block size (internal)
::
++  fits
  |=  x=@
  (lte (met bloq.size x) step.size)
--
