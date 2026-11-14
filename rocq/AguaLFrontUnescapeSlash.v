(** Raw-run validation and actual escape advancement are composed without
    assuming that the source string is valid. The failure arm returns zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontEscapeSur AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeDecode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontEscapeSur AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeDecode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeSlash.
Local Opaque word byte U W add eqb unescapeDecode.
Theorem unescape_slash p fuel classes validName byteName valueName hexName nextName s signal final :
  Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  step p(exec p fuel)(unescapeSlash validName byteName hexName nextName)s=Ok(signal,final) ->
  exists result,unescapeSlashModel fuel(heap s)classes(locals s 0)(locals s 2)(locals s 1)=Some result /\
    heap final=heap s /\ locals final 1=locals s 1 /\
    match result with UnescapeBad=>signal=Returned[W 0]
    |UnescapeNext next start=>signal=Normal /\ locals final 0=next /\ locals final 2=start end.
Proof.
  intros Valid Bytes Hex Name Next Run;unfold unescapeSlash in Run;escape_reduce Run.
  destruct(invoke p(exec p fuel)validName[locals s 2;locals s 0]s)as[[values mid]|error]eqn:Call;
    cbn[bind]in Run;[|discriminate].
  destruct(Valid fuel s(locals s 2)(locals s 0)values mid Call)as[value[Values[Same Model]]];subst values mid.
  escape_reduce Run;unfold unescapeSlashModel;rewrite Model.
  destruct(eqb value(W 0))eqn:Zero;escape_reduce Run.
  - injection Run as Signal State;subst signal final;exists UnescapeBad;repeat split;reflexivity.
  - unfold unescapeDecision,unescapeSimple,unescapeAt in Run;escape_reduce Run.
    unfold unescapeDecodeModel,unescapeSimpleModel.
    repeat first[escape_byte Run Bytes|unescape_hex4 Run Bytes Hex Name|unescape_next Run Next|escape_branch Run].
    all:injection Run as Signal State;subst signal final;cbn[andb orb];eexists;repeat split;reflexivity.
Qed.
Print Assumptions unescape_slash.
End AguaLFrontUnescapeSlash.
