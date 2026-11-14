(** An actual successful escape decode at a source backslash performs
    exactly one source unescape step, with its precise unconsumed suffix.
    Malformed trailing slashes are excluded by the real decoder result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeModel AguaLFrontSourceEscapeResult AguaLFrontSourceEscapeExact AguaLFrontSourceCodepoint
  Scan ScanEscapeStep.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice AguaLFrontEscapeModel
  AguaLFrontSourceEscapeResult AguaLFrontSourceEscapeExact AguaLFrontSourceCodepoint.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceEscapeStep.
Local Opaque word byte U W add sub eqb escapeOneModel.
Theorem physical_unescape_step m ending index ok cp next rest :
  frontRemaining m ending index=92%nat::rest ->
  escapeOneModel m ending index=[ok;cp;next] -> eqb ok(W 0)=false ->
  U cp<1114112 /\
  Scan.unescape(frontRemaining m ending index)=
    option_map(app(Scan.utf8Of(Z.to_nat(U cp))))(Scan.unescape(frontRemaining m ending next)).
Proof.
  intros Head Decode Valid.
  assert(Suffix:skipn(Datatypes.S(Z.to_nat(U index)))(firstn(Z.to_nat(U ending))(frontInput m))=rest).
  { replace(Datatypes.S(Z.to_nat(U index)))with(1+Z.to_nat(U index))%nat by lia.
    rewrite <-skipn_skipn;change(skipn 1(frontRemaining m ending index)=rest);rewrite Head;reflexivity. }
  destruct rest as[|d rest].
  - assert(Inside:(Z.to_nat(U index)<List.length(firstn(Z.to_nat(U ending))(frontInput m)))%nat).
    { pose proof(f_equal(@List.length nat)Head)as Length;unfold frontRemaining in Length;rewrite length_skipn in Length;cbn[List.length]in Length;lia. }
    pose proof(physical_escape_trailing m(Z.to_nat(U ending))(Z.to_nat(U index))
      ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))Inside Suffix)as Bad.
    rewrite !Z2Nat.id in Bad by apply(U_range _);rewrite !W_U,Decode in Bad;injection Bad as Flag CP Next.
    subst ok;rewrite X64Words.eqb_refl in Valid;discriminate.
  - pose proof(physical_escape_source_exact m(Z.to_nat(U ending))(Z.to_nat(U index))d rest
      ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))Suffix)as Source.
    rewrite !Z2Nat.id in Source by apply(U_range _);rewrite !W_U,Decode in Source.
    cbn[eraseEscapeWords]in Source;rewrite Valid in Source.
    assert(Step:ScanEscapeStep.afterSlash d rest=Some(Z.to_nat(U cp),frontRemaining m ending next)).
    { symmetry;exact Source. }
    split.
    + eapply physical_escape_codepoint;[rewrite Head;discriminate|exact Decode|exact Valid].
    +
    rewrite Head,ScanEscapeStep.unescape_slash,Step;reflexivity.
Qed.
Print Assumptions physical_unescape_step.
End AguaLFrontSourceEscapeStep.
