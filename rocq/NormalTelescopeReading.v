(** The actual retained constructor telescope has the same type reading as
    the executed field walk. This is a value equality, obtained from each
    checked normal field and its typed dependent continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono
  FieldWalkFacts FlatReading FlatTeleAcc U4Slots FieldInvariants InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module NormalTelescopeReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module IV:=InductiveValues.
Module FT:=FlatTelescopeAccessibility.
Module FI:=ConstructorFieldInvariants.
Module U4:=ConstructorU4Slots.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fieldsD_typeReading:forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest ->
  Scoped dep e -> forall rho,TypeAt cval env phi rho dep e ->
  interp cval env phi rho(readAt dep e)=
  IV.piFields C M H cval env phi rho(FT.readFields dep nds)
    (fun s=>interp cval env phi s(readAt(dep+n)rest)).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd;induction hd;intros hs rho ht.
  - cbn[FT.readFields IV.piFields];rewrite Nat.add_0_r;reflexivity.
  - assert(ha:Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
    assert(hopen:Scoped(S dep)(instantiate1 b(EFVar dep a)0))by(apply scoped_open_body;exact hs).
    assert(he:readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
    { apply closeN_open_binder;destruct hs;simpl in *;lia. }
    destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw.
    destruct hw as[hwa[hta[hwb htb]]].
    pose proof(proj2(FlatPositivityReading.flatD_typeReading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha rho(conj hwa hta)))as hn.
    change(interp cval env phi rho(readAt dep(EForall a b)))with
      (piV(interp cval env phi rho(readAt dep a))(fun x=>interp cval env phi(push x rho)(closeN dep 1 b))).
    cbn[FT.readFields IV.piFields];rewrite <-hn;apply piV_congr;intros x hx.
    rewrite <-he;replace(dep+S n)with(S dep+n)by lia;apply IHhd;[exact hopen|].
    unfold TypeAt;rewrite he;split;[apply hwb|apply htb];exact hx.
Qed.
Theorem fieldsD_retained_reading:forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest ->
  Scoped dep e -> forall rho,TypeAt cval env phi rho dep e ->
  interp cval env phi rho(readAt dep e)=
  interp cval env phi rho(readAt dep(closeTelescope nds dep rest)).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd hs rho ht.
  destruct(FI.fieldsD_scoped C M H cval env phi ops ctx prog hwh n dep e kinds ads nds rest hd hs)as[has[hns hrs]].
  destruct(fieldsD_lengths ops env ctx prog n dep e kinds ads nds rest hd)as[hk[ha hn]].
  rewrite(U4.closeN_telescope nds dep rest hns ltac:(destruct hrs;lia)),hn.
  transitivity(IV.piFields C M H cval env phi rho(FT.readFields dep nds)(fun s=>interp cval env phi s(readAt(dep+n)rest)));[|apply IV.piFields_interp].
  exact(fieldsD_typeReading ops ctx prog hwh n dep e kinds ads nds rest hd hs rho ht).
Qed.
End Reading.
End NormalTelescopeReading.
Print Assumptions NormalTelescopeReading.fieldsD_retained_reading.
