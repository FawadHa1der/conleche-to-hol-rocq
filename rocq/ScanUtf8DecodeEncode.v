(** Converse of the existing scalar encoding roundtrip: the strict decoder
    retains the exact original bytes. This proves reconstruction, not a
    normalization contract. The finite-fuel theorem keeps its actual fuel.

    ScanUtf8List.step is the accepted classified/checked pure-library
    decoder. Its source equations retain continuation checks, shortest-form
    bounds, surrogate exclusion, and the maximum Unicode scalar bound. The
    prefix lemmas below use those actual guards. The public source theorem
    derives all byte bounds from successful Scan.decodeUTF8 itself.

    Native String externs and the physical pool/string interner are outside
    this module. No axiom, decoder callback, or successful converse premise
    is introduced. This source draft has not yet been compiler/kernel checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8ByteClass ScanUtf8CheckedRange ScanUtf8Scalar
  ScanUtf8List ScanUtf8Encode ScanUtf8Roundtrip ScanDecodedBytes ScanDecodedScalars StringStorage.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8DecodeEncode.

Lemma range_bounds lo hi a : Scan.inRange lo hi a=true -> lo<=a<=hi.
Proof. unfold Scan.inRange;rewrite andb_true_iff,!Nat.leb_le;tauto. Qed.

Lemma encode_one a : a<128 -> ScanUtf8Encode.encode a=[a].
Proof.
  intro Bound;rewrite ScanUtf8Encode.encode_source by lia.
  unfold Scan.utf8Of;assert(Test:(a<?128)=true)by(apply Nat.ltb_lt;exact Bound).
  rewrite Test;reflexivity.
Qed.

Lemma encode_two a b : Scan.inRange 194 223 a=true -> Scan.cont b=true ->
  ScanUtf8Encode.encode((a-192)*64+b-128)=[a;b].
Proof.
  intros Lead Continuation;apply range_bounds in Lead.
  apply ScanUtf8CheckedRange.cont_bounds in Continuation.
  set(n:=(a-192)*64+b-128).
  assert(Bounds:128<=n<2048)by(unfold n;lia).
  pose proof(ScanUtf8Roundtrip.digits64 n)as[D0[D1[D2[M0[M1 M2]]]]].
  assert(Div:n/64=a-192)by(unfold n in *;lia).
  assert(Mod:n mod 64=b-128)by(unfold n in *;lia).
  change(ScanUtf8Encode.encode n=[a;b]).
  rewrite ScanUtf8Encode.encode_source by lia;unfold Scan.utf8Of.
  assert(Low:(n<?128)=false)by(apply Nat.ltb_ge;lia).
  assert(High:(n<?2048)=true)by(apply Nat.ltb_lt;lia).
  rewrite Low,High,Div,Mod.
  replace(192+(a-192))with a by lia.
  replace(128+(b-128))with b by lia;reflexivity.
Qed.

Lemma encode_three a b c : 224<=a<=239 ->
  ScanUtf8CheckedRange.second3 a b=true -> Scan.cont c=true ->
  ScanUtf8Encode.encode((a-224)*4096+(b-128)*64+c-128)=[a;b;c].
Proof.
  intros Lead Second Last.
  pose proof(ScanUtf8Scalar.second3_valid a b Second)as Continuation.
  apply ScanUtf8CheckedRange.cont_bounds in Continuation,Last.
  set(n:=(a-224)*4096+(b-128)*64+c-128).
  assert(Bounds:(2048<=Z.of_nat n<65536)%Z).
  { unfold n;unfold ScanUtf8CheckedRange.second3 in Second.
    destruct(a=?224)eqn:First.
    - apply Nat.eqb_eq in First;apply range_bounds in Second;lia.
    - apply Nat.eqb_neq in First;lia. }
  pose proof(ScanUtf8Roundtrip.digits64 n)as[D0[D1[D2[M0[M1 M2]]]]].
  assert(Div:n/4096=a-224)by(unfold n in *;lia).
  assert(Middle:(n/64)mod 64=b-128)by(unfold n in *;lia).
  assert(Mod:n mod 64=c-128)by(unfold n in *;lia).
  change(ScanUtf8Encode.encode n=[a;b;c]).
  rewrite ScanUtf8Encode.encode_source by lia;unfold Scan.utf8Of.
  assert(Low:(n<?128)=false)by(apply Nat.ltb_ge;lia).
  assert(Mid:(n<?2048)=false)by(apply Nat.ltb_ge;lia).
  assert(High:(n<?65536)=true).
  { apply Nat.ltb_lt;apply Nat2Z.inj_lt;change(Z.of_nat n<65536)%Z;lia. }
  rewrite Low,Mid,High,Div,Middle,Mod.
  replace(224+(a-224))with a by lia.
  replace(128+(b-128))with b by lia.
  replace(128+(c-128))with c by lia;reflexivity.
Qed.

Lemma encode_four a b c d : Scan.inRange 240 244 a=true ->
  ScanUtf8CheckedRange.second4 a b=true -> Scan.cont c=true -> Scan.cont d=true ->
  ScanUtf8Encode.encode((a-240)*262144+(b-128)*4096+(c-128)*64+d-128)=[a;b;c;d].
Proof.
  intros Lead Second Third Last;apply range_bounds in Lead.
  pose proof(ScanUtf8Scalar.second4_valid a b Second)as Continuation.
  apply ScanUtf8CheckedRange.cont_bounds in Continuation,Third,Last.
  set(n:=(a-240)*(64*4096)+(b-128)*4096+(c-128)*64+d-128).
  assert(Bounds:(65536<=Z.of_nat n<1114112)%Z).
  { unfold n;unfold ScanUtf8CheckedRange.second4 in Second.
    destruct(a=?240)eqn:First.
    - apply Nat.eqb_eq in First;apply range_bounds in Second;lia.
    - apply Nat.eqb_neq in First;destruct(a=?244)eqn:Final.
      + apply Nat.eqb_eq in Final;apply range_bounds in Second;lia.
      + apply Nat.eqb_neq in Final;lia. }
  assert(Recover:forall total q0 q1 q2 r0 r1 r2,
    total=(a-240)*(64*4096)+(b-128)*4096+(c-128)*64+d-128 ->
    total=64*q0+r0 -> q0=64*q1+r1 -> q1=64*q2+r2 ->
    r0<64 -> r1<64 -> r2<64 ->
    q2=a-240 /\ r2=b-128 /\ r1=c-128 /\ r0=d-128).
  { intros;lia. }
  pose proof(ScanUtf8Roundtrip.digits64 n)as[D0[D1[D2[M0[M1 M2]]]]].
  destruct(Recover n(n/64)(n/4096)(n/262144)
    (n mod 64)((n/64)mod 64)((n/4096)mod 64)
    eq_refl D0 D1 D2 M0 M1 M2)as[Div[SecondDigit[ThirdDigit Mod]]].
  change(ScanUtf8Encode.encode n=[a;b;c;d]).
  rewrite ScanUtf8Encode.encode_source by lia;unfold Scan.utf8Of.
  assert(Low:(n<?128)=false)by(apply Nat.ltb_ge;lia).
  assert(Mid:(n<?2048)=false)by(apply Nat.ltb_ge;lia).
  assert(High:(n<?65536)=false).
  { apply Nat.ltb_ge;apply Nat2Z.inj_le;change(65536<=Z.of_nat n)%Z;lia. }
  rewrite Low,Mid,High,Div,SecondDigit,ThirdDigit,Mod.
  replace(240+(a-240))with a by lia.
  replace(128+(b-128))with b by lia.
  replace(128+(c-128))with c by lia.
  replace(128+(d-128))with d by lia;reflexivity.
Qed.

(** The exact consumed prefix of every successful checked decoder step. *)
Theorem step_prefix bytes cp n : Forall(fun b=>b<256)bytes ->
  ScanUtf8List.step bytes=Some(cp,n) ->
  ScanUtf8Encode.encode cp=firstn n bytes.
Proof.
  intros Bytes Run;destruct bytes as[|a rest];[discriminate|].
  inversion Bytes as[|? ? A Tail];subst.
  unfold ScanUtf8List.step in Run.
  rewrite ScanUtf8ByteClass.first_range in Run by exact A.
  destruct(a<?128)eqn:Ascii.
  - apply Nat.ltb_lt in Ascii;inversion Run;subst cp n.
    change(ScanUtf8Encode.encode a=[a]);apply encode_one;exact Ascii.
  - apply Nat.ltb_ge in Ascii;destruct(a<?192)eqn:Continuation;[discriminate|].
    apply Nat.ltb_ge in Continuation;destruct(a<?224)eqn:Two.
    + apply Nat.ltb_lt in Two;destruct rest as[|b rest];[discriminate|].
      inversion Tail as[|? ? B More];subst.
      rewrite(ScanUtf8Scalar.assemble2 a b ltac:(lia) B)in Run.
      destruct(Scan.inRange 194 223 a && Scan.cont b)eqn:Valid;cbn[option_map]in Run;[|discriminate].
      apply andb_true_iff in Valid;destruct Valid as[Lead Last].
      inversion Run;subst cp n.
      change(ScanUtf8Encode.encode((a-192)*64+b-128)=[a;b]);apply encode_two;assumption.
    + apply Nat.ltb_ge in Two;destruct(a<?240)eqn:Three.
      * apply Nat.ltb_lt in Three;destruct rest as[|b rest];[discriminate|].
        destruct rest as[|c rest];[discriminate|].
        inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst.
        rewrite(ScanUtf8Scalar.assemble3 a b c ltac:(lia) B C)in Run.
        destruct(ScanUtf8CheckedRange.second3 a b && Scan.cont c)eqn:Valid;cbn[option_map]in Run;[|discriminate].
        apply andb_true_iff in Valid;destruct Valid as[Second Final].
        inversion Run;subst cp n.
        change(ScanUtf8Encode.encode((a-224)*4096+(b-128)*64+c-128)=[a;b;c]).
        apply encode_three;[lia|exact Second|exact Final].
      * apply Nat.ltb_ge in Three;destruct(a<?248)eqn:Four;[|discriminate].
        apply Nat.ltb_lt in Four;destruct rest as[|b rest];[discriminate|].
        destruct rest as[|c rest];[discriminate|];destruct rest as[|d rest];[discriminate|].
        inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst;
          inversion Last as[|? ? D Final];subst.
        rewrite(ScanUtf8Scalar.assemble4 a b c d ltac:(lia) B C D)in Run.
        destruct(Scan.inRange 240 244 a && ScanUtf8CheckedRange.second4 a b &&
          Scan.cont c && Scan.cont d)eqn:Valid;cbn[option_map]in Run;[|discriminate].
        repeat rewrite andb_true_iff in Valid;destruct Valid as[[[Lead Second]Third]Fourth].
        inversion Run;subst cp n.
        change(ScanUtf8Encode.encode((a-240)*262144+(b-128)*4096+(c-128)*64+d-128)=[a;b;c;d]).
        apply encode_four;assumption.
Qed.

Theorem step_split bytes cp n : Forall(fun b=>b<256)bytes ->
  ScanUtf8List.step bytes=Some(cp,n) ->
  bytes=ScanUtf8Encode.encode cp++skipn n bytes.
Proof.
  intros Bytes Step;rewrite(step_prefix bytes cp n Bytes Step).
  symmetry;apply firstn_skipn.
Qed.

(** No fuel replacement or extra successful readback premise is used. *)
Theorem fuel_reencode fuel bytes scalars : Forall(fun b=>b<256)bytes ->
  ScanUtf8List.decodeFuel fuel bytes=Some scalars ->
  ScanUtf8Encode.encodeList scalars=bytes.
Proof.
  revert bytes scalars;induction fuel as[|fuel IH];intros bytes scalars Bytes Run;[discriminate|].
  destruct bytes as[|a rest];[inversion Run;reflexivity|].
  cbn[ScanUtf8List.decodeFuel]in Run.
  destruct(ScanUtf8List.step(a::rest))as[[cp n]|]eqn:Step;[|discriminate].
  destruct(ScanUtf8List.decodeFuel fuel(skipn n(a::rest)))as[tail|]eqn:Tail;[|discriminate].
  cbn[option_map]in Run;inversion Run;subst scalars.
  change(ScanUtf8Encode.encode cp++ScanUtf8Encode.encodeList tail=a::rest).
  rewrite(IH (skipn n(a::rest))tail(ScanUtf8List.bytes_skipn n(a::rest)Bytes)Tail).
  rewrite(step_prefix(a::rest)cp n Bytes Step);apply firstn_skipn.
Qed.

(** Successful source decoding derives byte bounds, hence this final exact
    reconstruction statement needs no externally supplied byte invariant. *)
Theorem decoded bytes scalars : Scan.decodeUTF8 bytes=Some scalars ->
  ScanUtf8Encode.encodeList scalars=bytes.
Proof.
  intro Run;pose proof(ScanDecodedBytes.decoded bytes scalars Run)as Bytes.
  rewrite <-ScanUtf8List.source in Run by exact Bytes.
  unfold ScanUtf8List.decode in Run;eapply fuel_reencode;[exact Bytes|exact Run].
Qed.

Theorem decoded_iff bytes scalars : Scan.decodeUTF8 bytes=Some scalars <->
  Forall ScanUtf8Roundtrip.Scalar scalars /\ bytes=ScanUtf8Encode.encodeList scalars.
Proof.
  split.
  - intro Run;split;[exact(ScanDecodedScalars.decoded bytes scalars Run)|].
    symmetry;exact(decoded bytes scalars Run).
  - intros[Scalars ->];apply ScanUtf8Roundtrip.list_roundtrip;exact Scalars.
Qed.

Theorem decoder_injective left right scalars :
  Scan.decodeUTF8 left=Some scalars -> Scan.decodeUTF8 right=Some scalars -> left=right.
Proof.
  intros Left Right;pose proof(decoded left scalars Left);pose proof(decoded right scalars Right);congruence.
Qed.

Theorem valid_iff bytes : Scan.validUTF8 bytes=true <-> StringStorage.Valid bytes.
Proof.
  unfold Scan.validUTF8,StringStorage.Valid,StringStorage.Encoded.
  destruct(Scan.decodeUTF8 bytes)as[scalars|]eqn:Run.
  - split;intros _.
    + exists scalars;apply(proj1(decoded_iff bytes scalars));exact Run.
    + reflexivity.
  - split;[discriminate|].
    intros[scalars[Scalars Bytes]];subst bytes.
    rewrite ScanUtf8Roundtrip.list_roundtrip in Run by exact Scalars;discriminate.
Qed.

End ScanUtf8DecodeEncode.
Print Assumptions ScanUtf8DecodeEncode.step_prefix.
Print Assumptions ScanUtf8DecodeEncode.fuel_reencode.
Print Assumptions ScanUtf8DecodeEncode.decoded.
Print Assumptions ScanUtf8DecodeEncode.decoded_iff.
Print Assumptions ScanUtf8DecodeEncode.decoder_injective.
Print Assumptions ScanUtf8DecodeEncode.valid_iff.
