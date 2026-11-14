(** The direct source key classifier with its byte observations made explicit.
    Every source branch is retained; this is a source proof interface, separate
    from the actual L decision trees. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursor ScanFastKey.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontKeyOracle.
Definition lit1 (read:nat->nat) c0 :=
 (read 0 =? c0).
Definition lit2 (read:nat->nat) c0 c1 :=
 (read 0 =? c0) && (read 1 =? c1).
Definition lit3 (read:nat->nat) c0 c1 c2 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2).
Definition lit4 (read:nat->nat) c0 c1 c2 c3 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3).
Definition lit5 (read:nat->nat) c0 c1 c2 c3 c4 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4).
Definition lit6 (read:nat->nat) c0 c1 c2 c3 c4 c5 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4) && (read 5 =? c5).
Definition lit7 (read:nat->nat) c0 c1 c2 c3 c4 c5 c6 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4) && (read 5 =? c5) && (read 6 =? c6).
Definition lit8 (read:nat->nat) c0 c1 c2 c3 c4 c5 c6 c7 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4) && (read 5 =? c5) && (read 6 =? c6) && (read 7 =? c7).
Definition lit9 (read:nat->nat) c0 c1 c2 c3 c4 c5 c6 c7 c8 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4) && (read 5 =? c5) && (read 6 =? c6) && (read 7 =? c7) && (read 8 =? c8).
Definition lit10 (read:nat->nat) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 :=
 (read 0 =? c0) && (read 1 =? c1) && (read 2 =? c2) && (read 3 =? c3) && (read 4 =? c4) && (read 5 =? c5) && (read 6 =? c6) && (read 7 =? c7) && (read 8 =? c8) && (read 9 =? c9).
Definition keyOracle (read:nat->nat)(first kl:nat):Key :=
  match first with
  | 97 =>   
    if (kl =? 3) then
      if lit2 read 112 112 then kApp  
      else if lit2 read 114 103 then kArg  
      else if lit2 read 108 108 then kAll  
      else kUnknown
    else if (kl =? 5) then
      if lit4 read 120 105 111 109 then kAxiom  
      else kUnknown
    else kUnknown
  | 98 =>   
    if (kl =? 4) then
      if lit3 read 111 100 121 then kBody  
      else if lit3 read 118 97 114 then kBvar  
      else kUnknown
    else if (kl =? 10) then
      if lit9 read 105 110 100 101 114 73 110 102 111 then
        kBinderInfo  
      else kUnknown
    else kUnknown
  | 99 =>   
    if (kl =? 5) then
      if lit4 read 111 110 115 116 then kConst  
      else if lit4 read 116 111 114 115 then kCtors  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 116 111 114 then kCtor  
      else if lit3 read 105 100 120 then kCidx  
      else kUnknown
    else kUnknown
  | 100 =>   
    if (kl =? 3) then
      if lit2 read 101 102 then kDef  
      else kUnknown
    else kUnknown
  | 102 =>   
    if (kl =? 2) then
      if lit1 read 110 then kFn  
      else kUnknown
    else if (kl =? 7) then
      if lit6 read 111 114 97 108 108 69 then kForallE  
      else kUnknown
    else kUnknown
  | 104 =>   
    if (kl =? 5) then
      if lit4 read 105 110 116 115 then kHints  
      else kUnknown
    else kUnknown
  | 105 =>   
    if (kl =? 2) then
      if lit1 read 101 then kIe  
      else if lit1 read 110 then kIn  
      else if lit1 read 108 then kIl  
      else kUnknown
    else if (kl =? 1) then
      kI
    else if (kl =? 3) then
      if lit2 read 100 120 then kIdx  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 109 97 120 then kImax  
      else kUnknown
    else if (kl =? 9) then
      if lit8 read 110 100 117 99 116 105 118 101 then
        kInductive  
      else kUnknown
    else if (kl =? 5) then
      if lit4 read 115 82 101 99 then kIsRec  
      else kUnknown
    else if (kl =? 11) then
      if lit10 read 115 82 101 102 108 101 120 105 118 101 then
        kIsReflexive  
      else kUnknown
    else if (kl =? 8) then
      if lit7 read 115 85 110 115 97 102 101 then kIsUnsafe  
      else kUnknown
    else if (kl =? 6) then
      if lit5 read 110 100 117 99 116 then kInduct  
      else kUnknown
    else kUnknown
  | 107 =>   
    if (kl =? 4) then
      if lit3 read 105 110 100 then kKind  
      else kUnknown
    else if (kl =? 1) then
      kK
    else kUnknown
  | 108 =>   
    if (kl =? 3) then
      if lit2 read 97 109 then kLam  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 101 116 69 then kLetE  
      else kUnknown
    else if (kl =? 11) then
      if lit10 read 101 118 101 108 80 97 114 97 109 115 then
        kLevelParams  
      else kUnknown
    else kUnknown
  | 109 =>   
    if (kl =? 3) then
      if lit2 read 97 120 then kMax  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 101 116 97 then kMeta  
      else kUnknown
    else kUnknown
  | 110 =>   
    if (kl =? 4) then
      if lit3 read 97 109 101 then kName  
      else kUnknown
    else if (kl =? 3) then
      if lit2 read 117 109 then kNum  
      else kUnknown
    else if (kl =? 6) then
      if lit5 read 97 116 86 97 108 then kNatVal  
      else if lit5 read 111 110 100 101 112 then kNondep  
      else kUnknown
    else if (kl =? 7) then
      if lit6 read 102 105 101 108 100 115 then kNfields  
      else kUnknown
    else if (kl =? 9) then
      if lit8 read 117 109 80 97 114 97 109 115 then
        kNumParams  
      else if lit8 read 117 109 70 105 101 108 100 115 then
        kNumFields  
      else if lit8 read 117 109 77 105 110 111 114 115 then
        kNumMinors  
      else if lit8 read 117 109 78 101 115 116 101 100 then
        kNumNested  
      else kUnknown
    else if (kl =? 10) then
      if lit9 read 117 109 73 110 100 105 99 101 115 then
        kNumIndices  
      else if lit9 read 117 109 77 111 116 105 118 101 115 then
        kNumMotives  
      else kUnknown
    else kUnknown
  | 111 =>   
    if (kl =? 6) then
      if lit5 read 112 97 113 117 101 then kOpaque  
      else kUnknown
    else kUnknown
  | 112 =>   
    if (kl =? 3) then
      if lit2 read 114 101 then kPre  
      else kUnknown
    else if (kl =? 5) then
      if lit4 read 97 114 97 109 then kParam  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 114 111 106 then kProj  
      else kUnknown
    else kUnknown
  | 113 =>   
    if (kl =? 4) then
      if lit3 read 117 111 116 then kQuot  
      else kUnknown
    else kUnknown
  | 114 =>   
    if (kl =? 4) then
      if lit3 read 101 99 115 then kRecs  
      else kUnknown
    else if (kl =? 5) then
      if lit4 read 117 108 101 115 then kRules  
      else kUnknown
    else if (kl =? 3) then
      if lit2 read 104 115 then kRhs  
      else kUnknown
    else if (kl =? 7) then
      if lit6 read 101 103 117 108 97 114 then kRegular  
      else kUnknown
    else kUnknown
  | 115 =>   
    if (kl =? 3) then
      if lit2 read 116 114 then kStr  
      else kUnknown
    else if (kl =? 4) then
      if lit3 read 111 114 116 then kSort  
      else if lit3 read 117 99 99 then kSucc  
      else kUnknown
    else if (kl =? 6) then
      if lit5 read 116 114 117 99 116 then kStruct  
      else if lit5 read 116 114 86 97 108 then kStrVal  
      else if lit5 read 97 102 101 116 121 then kSafety  
      else kUnknown
    else kUnknown
  | 116 =>   
    if (kl =? 4) then
      if lit3 read 121 112 101 then kType  
      else kUnknown
    else if (kl =? 8) then
      if lit7 read 121 112 101 78 97 109 101 then kTypeName  
      else kUnknown
    else if (kl =? 3) then
      if lit2 read 104 109 then kThm  
      else kUnknown
    else if (kl =? 5) then
      if lit4 read 121 112 101 115 then kTypes  
      else kUnknown
    else kUnknown
  | 117 =>   
    if (kl =? 2) then
      if lit1 read 115 then kUs  
      else kUnknown
    else kUnknown
  | 118 =>   
    if (kl =? 5) then
      if lit4 read 97 108 117 101 then kValue  
      else kUnknown
    else kUnknown
  | _ => kUnknown
  end.
Definition keyCode (k:Key) : nat := match k with
 | kUnknown=>0
 | kAll=>1
 | kApp=>2
 | kArg=>3
 | kAxiom=>4
 | kBinderInfo=>5
 | kBody=>6
 | kBvar=>7
 | kCidx=>8
 | kConst=>9
 | kCtor=>10
 | kCtors=>11
 | kDef=>12
 | kFn=>13
 | kForallE=>14
 | kHints=>15
 | kI=>16
 | kIdx=>17
 | kIe=>18
 | kIl=>19
 | kImax=>20
 | kIn=>21
 | kInduct=>22
 | kInductive=>23
 | kIsRec=>24
 | kIsReflexive=>25
 | kIsUnsafe=>26
 | kK=>27
 | kKind=>28
 | kLam=>29
 | kLetE=>30
 | kLevelParams=>31
 | kMax=>32
 | kMeta=>33
 | kName=>34
 | kNatVal=>35
 | kNfields=>36
 | kNondep=>37
 | kNum=>38
 | kNumFields=>39
 | kNumIndices=>40
 | kNumMinors=>41
 | kNumMotives=>42
 | kNumNested=>43
 | kNumParams=>44
 | kOpaque=>45
 | kParam=>46
 | kPre=>47
 | kProj=>48
 | kQuot=>49
 | kRecs=>50
 | kRegular=>51
 | kRhs=>52
 | kRules=>53
 | kSafety=>54
 | kSort=>55
 | kStr=>56
 | kStrVal=>57
 | kStruct=>58
 | kSucc=>59
 | kThm=>60
 | kType=>61
 | kTypeName=>62
 | kTypes=>63
 | kUs=>64
 | kValue=>65 end.
Definition knownHeads := [105;100;110;104;111;115;116;113;114;118;107;117;112;108;99;97;98;109;102]%nat.
Lemma unknown read first kl : ~In first knownHeads -> keyOracle read first kl=ScanTypes.kUnknown.
Proof.
 intro Missing;unfold keyOracle.
 repeat match goal with |-context[if ?test then ?yes else ?no]=>
   let arm:=fresh "arm" in generalize(if test then yes else no);intro arm end.
 do 123 (destruct first as [|first];[solve[reflexivity|exfalso;apply Missing;cbn [knownHeads In];tauto]|]).
 reflexivity.
Qed.
Theorem source b i kl :
 keyOracle (fun k=>ScanCursor.byteAt b(i+1+1+k)) (ScanCursor.byteAt b(i+1)) kl =
 ScanFastKey.keyAt b i kl.
Proof.
 unfold keyOracle,ScanFastKey.keyAt;
 unfold lit1, lit2, lit3, lit4, lit5, lit6, lit7, lit8, lit9, lit10, ScanFastKey.lit1, ScanFastKey.lit2, ScanFastKey.lit3, ScanFastKey.lit4, ScanFastKey.lit5, ScanFastKey.lit6, ScanFastKey.lit7, ScanFastKey.lit8, ScanFastKey.lit9, ScanFastKey.lit10;
 cbn beta zeta;repeat rewrite Nat.add_0_r;reflexivity.
Qed.
Print Assumptions source.
End AguaLFrontKeyOracle.
