(** The declaration validators' actual closing checks equal the direct
    source trailing-comma and eleven-bit required-mask conditions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclarationMasks AguaLFrontDeclClose
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceDeclMember AguaLFrontSourceNatListWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclarationMasks AguaLFrontDeclClose
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceDeclMember AguaLFrontSourceNatListWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclClose.
Definition declCloseSource position want seen required:=
 if want&&negb(Nat.eqb seen 0)then W 0 else
 if negb(Nat.eqb(Nat.land seen required)required)then W 0 else W(Z.of_nat(Datatypes.S position)).
Local Opaque word U W eqb add evalBin.
Theorem decl_close_source s position want seen required:
 locals s 2%nat=W(Z.of_nat seen)->(seen<2048)%nat->(required<2048)%nat->
 declCloseValue(Z.of_nat required)(declSourceMember s(MemberClose position want))=
 declCloseSource position want seen required.
Proof.
 intros Seen SeenBound RequiredBound;unfold declCloseValue,declCloseSource;
 cbn[declSourceMember setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb].
 rewrite Seen,declaration_and_word by assumption.
 assert(Want:negb(eqb(W(Z.of_nat(wantCode want)))(W 0))=want)by(destruct want;reflexivity).
 rewrite Want;change(W 0)with(W(Z.of_nat 0));rewrite !declaration_word_eq by(first[assumption|apply declaration_land;assumption|lia]).
 rewrite natural_increment;reflexivity.
Qed.
End AguaLFrontSourceDeclClose.
Print Assumptions AguaLFrontSourceDeclClose.decl_close_source.
