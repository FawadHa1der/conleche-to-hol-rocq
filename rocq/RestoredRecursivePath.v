(** A retained recursive Pi path is exactly the telescope that the source
    IH generator reopens. This constructs its actual open variables and
    leaf; no path-equivalence or Pi-injectivity premise is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono U4Slots FlatFieldTelescope TelescopeRecursiveCalls RestoredCtorReading RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredRecursivePath.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Fixpoint restoredVars f ds dt fs:=match fs with
  |[]=>[]|a::fs=>let v:=EFVar dt(replaceFVars f a)in v::restoredVars(update f ds v)(S ds)(S dt)fs end.
Lemma restoredVars_length:forall fs f ds dt,length(restoredVars f ds dt fs)=length fs.
Proof. induction fs;intros;cbn[restoredVars length];[reflexivity|f_equal;apply IHfs]. Qed.
Theorem restored_open:forall fs ds dt leaf f,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->
  let vs:=restoredVars f ds dt fs in
  openPisAtFvars(length fs)(replaceFVars f(closeTelescope fs ds leaf))dt=
    Some(vs,replaceFVars(imagesAfter f ds vs)leaf).
Proof.
  induction fs as[|a fs ih];intros ds dt leaf f hfs hl hc;[reflexivity|].
  destruct hfs as[ha hfs].
  assert(hscope:Scoped(S ds)(closeTelescope fs(S ds)leaf)).
  { apply RestoredCtorReading.closed_telescope_scope;[exact hfs|replace(S ds+length fs)with(ds+length(a::fs))by(simpl;lia);exact hl]. }
  cbn[restoredVars length closeTelescope replaceFVars openPisAtFvars].
  rewrite reopen_replace by(exact hc||destruct hscope as[_ hb];lia).
  rewrite(ih(S ds)(S dt)leaf(update f ds(EFVar dt(replaceFVars f a)))hfs
    ltac:(replace(S ds+length fs)with(ds+length(a::fs))by(simpl;lia);exact hl)
    (update_closed f ds(EFVar dt(replaceFVars f a))hc eq_refl));reflexivity.
Qed.
Theorem path_telescope:forall ctx ds nf fs leaf,FlatFieldTelescope.Path ctx ds nf fs leaf->
  nf=closeTelescope fs ds leaf /\ ConstructorU4Slots.FieldsScoped ds fs.
Proof.
  intros ctx ds nf fs leaf hp;induction hp.
  - split;[reflexivity|exact I].
  - destruct IHhp as[hn hf];split;[cbn[closeTelescope];rewrite <-hn;reflexivity|split;assumption].
Qed.
Theorem leafPath_open:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->forall f dt,ClosedImages f->
  let vs:=restoredVars f ds dt fs in
  openPisAtFvars(length fs)(replaceFVars f nf)dt=Some(vs,replaceFVars(imagesAfter f ds vs)leaf).
Proof.
  intros ctx ids ds nf fs leaf t[hp[hs hrest]]f dt hc;destruct(path_telescope _ _ _ _ _ hp)as[-> hfs].
  apply restored_open;assumption.
Qed.
Theorem ihParts_path:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->forall f dt g c,ClosedImages f->
  let vs:=restoredVars f ds dt fs in
  ihParts g c(length fs)(replaceFVars f nf)dt=Some(vs,
    skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs(replaceFVars(imagesAfter f ds vs)leaf))).
Proof. intros ctx ids ds nf fs leaf t hp f dt g c hc;unfold ihParts;rewrite(leafPath_open _ _ _ _ _ _ _ hp f dt hc);reflexivity. Qed.
End RestoredRecursivePath.
Print Assumptions RestoredRecursivePath.ihParts_path.
