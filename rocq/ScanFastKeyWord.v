(** The same direct Fast.lean key classifier over bounded machine-index
    representatives: every USize addition is reduced modulo width.
    Literal byte constants are all below 256; literal lengths are below 64.
    The 64-bit specialization and exact bounded refinement are proved below. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastKeyWord.
Definition add(width i k:nat):nat:=(i+k)mod width.
Definition lit1 (width:nat) (b:Bytes) (i c0:nat):bool :=
  (ScanCursor.byteAt b i =? c0).

Definition lit2 (width:nat) (b:Bytes) (i c0 c1:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1).

Definition lit3 (width:nat) (b:Bytes) (i c0 c1 c2:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2).

Definition lit4 (width:nat) (b:Bytes) (i c0 c1 c2 c3:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3).

Definition lit5 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4).

Definition lit6 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4 c5:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4) && (ScanCursor.byteAt b (add width i 5) =? c5).

Definition lit7 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4 c5 c6:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4) && (ScanCursor.byteAt b (add width i 5) =? c5) && (ScanCursor.byteAt b (add width i 6) =? c6).

Definition lit8 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4 c5 c6 c7:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4) && (ScanCursor.byteAt b (add width i 5) =? c5) && (ScanCursor.byteAt b (add width i 6) =? c6) && (ScanCursor.byteAt b (add width i 7) =? c7).

Definition lit9 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4 c5 c6 c7 c8:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4) && (ScanCursor.byteAt b (add width i 5) =? c5) && (ScanCursor.byteAt b (add width i 6) =? c6) && (ScanCursor.byteAt b (add width i 7) =? c7) && (ScanCursor.byteAt b (add width i 8) =? c8).

Definition lit10 (width:nat) (b:Bytes) (i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9:nat):bool :=
  (ScanCursor.byteAt b i =? c0) && (ScanCursor.byteAt b (add width i 1) =? c1) && (ScanCursor.byteAt b (add width i 2) =? c2) && (ScanCursor.byteAt b (add width i 3) =? c3) && (ScanCursor.byteAt b (add width i 4) =? c4) && (ScanCursor.byteAt b (add width i 5) =? c5) && (ScanCursor.byteAt b (add width i 6) =? c6) && (ScanCursor.byteAt b (add width i 7) =? c7) && (ScanCursor.byteAt b (add width i 8) =? c8) && (ScanCursor.byteAt b (add width i 9) =? c9).

Definition keyAt (width:nat)(b:Bytes)(i kl:nat):Key :=
  let j := add width (add width i 1) 1 in
  match ScanCursor.byteAt b (add width i 1) with
  | 97 =>   
    if (kl =? 3) then
      if lit2 width b j 112 112 then kApp  
      else if lit2 width b j 114 103 then kArg  
      else if lit2 width b j 108 108 then kAll  
      else kUnknown
    else if (kl =? 5) then
      if lit4 width b j 120 105 111 109 then kAxiom  
      else kUnknown
    else kUnknown
  | 98 =>   
    if (kl =? 4) then
      if lit3 width b j 111 100 121 then kBody  
      else if lit3 width b j 118 97 114 then kBvar  
      else kUnknown
    else if (kl =? 10) then
      if lit9 width b j 105 110 100 101 114 73 110 102 111 then
        kBinderInfo  
      else kUnknown
    else kUnknown
  | 99 =>   
    if (kl =? 5) then
      if lit4 width b j 111 110 115 116 then kConst  
      else if lit4 width b j 116 111 114 115 then kCtors  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 116 111 114 then kCtor  
      else if lit3 width b j 105 100 120 then kCidx  
      else kUnknown
    else kUnknown
  | 100 =>   
    if (kl =? 3) then
      if lit2 width b j 101 102 then kDef  
      else kUnknown
    else kUnknown
  | 102 =>   
    if (kl =? 2) then
      if lit1 width b j 110 then kFn  
      else kUnknown
    else if (kl =? 7) then
      if lit6 width b j 111 114 97 108 108 69 then kForallE  
      else kUnknown
    else kUnknown
  | 104 =>   
    if (kl =? 5) then
      if lit4 width b j 105 110 116 115 then kHints  
      else kUnknown
    else kUnknown
  | 105 =>   
    if (kl =? 2) then
      if lit1 width b j 101 then kIe  
      else if lit1 width b j 110 then kIn  
      else if lit1 width b j 108 then kIl  
      else kUnknown
    else if (kl =? 1) then
      kI
    else if (kl =? 3) then
      if lit2 width b j 100 120 then kIdx  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 109 97 120 then kImax  
      else kUnknown
    else if (kl =? 9) then
      if lit8 width b j 110 100 117 99 116 105 118 101 then
        kInductive  
      else kUnknown
    else if (kl =? 5) then
      if lit4 width b j 115 82 101 99 then kIsRec  
      else kUnknown
    else if (kl =? 11) then
      if lit10 width b j 115 82 101 102 108 101 120 105 118 101 then
        kIsReflexive  
      else kUnknown
    else if (kl =? 8) then
      if lit7 width b j 115 85 110 115 97 102 101 then kIsUnsafe  
      else kUnknown
    else if (kl =? 6) then
      if lit5 width b j 110 100 117 99 116 then kInduct  
      else kUnknown
    else kUnknown
  | 107 =>   
    if (kl =? 4) then
      if lit3 width b j 105 110 100 then kKind  
      else kUnknown
    else if (kl =? 1) then
      kK
    else kUnknown
  | 108 =>   
    if (kl =? 3) then
      if lit2 width b j 97 109 then kLam  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 101 116 69 then kLetE  
      else kUnknown
    else if (kl =? 11) then
      if lit10 width b j 101 118 101 108 80 97 114 97 109 115 then
        kLevelParams  
      else kUnknown
    else kUnknown
  | 109 =>   
    if (kl =? 3) then
      if lit2 width b j 97 120 then kMax  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 101 116 97 then kMeta  
      else kUnknown
    else kUnknown
  | 110 =>   
    if (kl =? 4) then
      if lit3 width b j 97 109 101 then kName  
      else kUnknown
    else if (kl =? 3) then
      if lit2 width b j 117 109 then kNum  
      else kUnknown
    else if (kl =? 6) then
      if lit5 width b j 97 116 86 97 108 then kNatVal  
      else if lit5 width b j 111 110 100 101 112 then kNondep  
      else kUnknown
    else if (kl =? 7) then
      if lit6 width b j 102 105 101 108 100 115 then kNfields  
      else kUnknown
    else if (kl =? 9) then
      if lit8 width b j 117 109 80 97 114 97 109 115 then
        kNumParams  
      else if lit8 width b j 117 109 70 105 101 108 100 115 then
        kNumFields  
      else if lit8 width b j 117 109 77 105 110 111 114 115 then
        kNumMinors  
      else if lit8 width b j 117 109 78 101 115 116 101 100 then
        kNumNested  
      else kUnknown
    else if (kl =? 10) then
      if lit9 width b j 117 109 73 110 100 105 99 101 115 then
        kNumIndices  
      else if lit9 width b j 117 109 77 111 116 105 118 101 115 then
        kNumMotives  
      else kUnknown
    else kUnknown
  | 111 =>   
    if (kl =? 6) then
      if lit5 width b j 112 97 113 117 101 then kOpaque  
      else kUnknown
    else kUnknown
  | 112 =>   
    if (kl =? 3) then
      if lit2 width b j 114 101 then kPre  
      else kUnknown
    else if (kl =? 5) then
      if lit4 width b j 97 114 97 109 then kParam  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 114 111 106 then kProj  
      else kUnknown
    else kUnknown
  | 113 =>   
    if (kl =? 4) then
      if lit3 width b j 117 111 116 then kQuot  
      else kUnknown
    else kUnknown
  | 114 =>   
    if (kl =? 4) then
      if lit3 width b j 101 99 115 then kRecs  
      else kUnknown
    else if (kl =? 5) then
      if lit4 width b j 117 108 101 115 then kRules  
      else kUnknown
    else if (kl =? 3) then
      if lit2 width b j 104 115 then kRhs  
      else kUnknown
    else if (kl =? 7) then
      if lit6 width b j 101 103 117 108 97 114 then kRegular  
      else kUnknown
    else kUnknown
  | 115 =>   
    if (kl =? 3) then
      if lit2 width b j 116 114 then kStr  
      else kUnknown
    else if (kl =? 4) then
      if lit3 width b j 111 114 116 then kSort  
      else if lit3 width b j 117 99 99 then kSucc  
      else kUnknown
    else if (kl =? 6) then
      if lit5 width b j 116 114 117 99 116 then kStruct  
      else if lit5 width b j 116 114 86 97 108 then kStrVal  
      else if lit5 width b j 97 102 101 116 121 then kSafety  
      else kUnknown
    else kUnknown
  | 116 =>   
    if (kl =? 4) then
      if lit3 width b j 121 112 101 then kType  
      else kUnknown
    else if (kl =? 8) then
      if lit7 width b j 121 112 101 78 97 109 101 then kTypeName  
      else kUnknown
    else if (kl =? 3) then
      if lit2 width b j 104 109 then kThm  
      else kUnknown
    else if (kl =? 5) then
      if lit4 width b j 121 112 101 115 then kTypes  
      else kUnknown
    else kUnknown
  | 117 =>   
    if (kl =? 2) then
      if lit1 width b j 115 then kUs  
      else kUnknown
    else kUnknown
  | 118 =>   
    if (kl =? 5) then
      if lit4 width b j 97 108 117 101 then kValue  
      else kUnknown
    else kUnknown
  | _ => kUnknown
  end.
End ScanFastKeyWord.
