(** Exact source interpretation of sub_rec's closing checks. The actual
    trailing-comma, required-field mask and four payload slots are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontRecordMasks
 AguaLFrontSourceMemberView AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember
 AguaLFrontSubRecordClose AguaLFrontSourceNatListWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontRecordMasks
 AguaLFrontSourceMemberView AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember
 AguaLFrontSubRecordClose AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordClose.
Definition closeSource s position want seen required:=
 if want&&negb(Nat.eqb seen 0)then subRecordError else
 if negb(Nat.eqb(Nat.land seen required)required)then subRecordError else
 [W(Z.of_nat(Datatypes.S position));locals s 6%nat;locals s 7%nat;locals s 8%nat;locals s 9%nat].
Local Opaque word U W eqb add evalBin.
Theorem sub_close_source s position want seen required:
 locals s 5%nat=W(Z.of_nat seen) ->locals s 2%nat=W(Z.of_nat required) ->
 (seen<32)%nat ->(required<32)%nat ->
 subCloseValue(subMemberState s(MemberClose position want))=closeSource s position want seen required.
Proof.
 intros Seen Required SeenBound RequiredBound.
 unfold subCloseValue;cbn[subMemberState setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb].
 rewrite Seen,Required,mask_and_word by assumption.
 assert(Want:negb(eqb(W(Z.of_nat(wantCode want)))(W 0))=want)by(destruct want;reflexivity).
 rewrite Want;change(W 0)with(W(Z.of_nat 0)).
 rewrite !mask_word_eq by(first[assumption|apply mask_land;assumption|lia]).
 rewrite natural_increment;reflexivity.
Qed.
End AguaLFrontSourceRecordClose.
Print Assumptions AguaLFrontSourceRecordClose.sub_close_source.
