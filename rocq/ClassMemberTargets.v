(** Class positions and mutual-member positions are distinct. The source
    class lookup and K53 field check identify the member of each restored
    recursive leaf, without assuming that the two orders coincide. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ReplacementSpines CrestReturnFacts ConstructorBatchFacts ClassFieldFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMemberTargets.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition NameMap p ms:=forall c m,nth_error ms c=Some m->
  InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)(majorInd m)=majorMember m.
Theorem targetMajorOf_name:forall env p ctors pfvs fvs ty m,
  targetMajorOf env p ctors pfvs fvs ty=ret m->
  InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)(majorInd m)=majorMember m.
Proof.
  intros env p ctors pfvs fvs ty m hr;unfold targetMajorOf in hr.
  destruct(getAppFn ty)eqn:hhead;try discriminate.
  destruct(InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)n)as[q|]eqn:hq.
  - apply bind_ok in hr as[ms[hms hr]];apply bind_ok in hr as[cs[hcs hr]];apply bind_ok in hr as[[] [hg hr]].
    inversion hr;subst m;exact hq.
  - apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[q[hq' hr]];
      apply bind_ok in hr as[[] [hd hr]];apply bind_ok in hr as[[] [ho hr]];
      apply bind_ok in hr as[r[hinst hr]];apply bind_ok in hr as[ok[he hr]];apply bind_ok in hr as[[] [hg' hr]].
    inversion hr;subst m;exact hq.
Qed.
Theorem classMajors_names:forall ops env p ctors pfvs keys ms,
  classMajors ops env p ctors pfvs keys=ret ms->NameMap p ms.
Proof.
  intros ops env p ctors pfvs keys;induction keys as[|key keys ih];intros ms hr c m hm;cbn[classMajors]in hr.
  - inversion hr;subst;destruct c;discriminate.
  - apply bind_ok in hr as[maj[hmaj hr]];apply bind_ok in hr as[[] [hpin hr]];apply bind_ok in hr as[rest[hrest hr]].
    inversion hr;subst ms;destruct c;simpl in hm.
    + inversion hm;subst;exact(targetMajorOf_name env p ctors pfvs pfvs _ m hmaj).
    + exact(ih rest hrest c m hm).
Qed.
Theorem checked_names:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->NameMap p ms.
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[] [hg hr]];inversion hr;subst.
  exact(classMajors_names _ _ _ _ _ _ _ hmaj).
Qed.
Theorem classesNfs_names:forall ops env p tys tbl ms out,
  NameMap p ms->classesNfs ops env p tys tbl ms=ret out->NameMap p out.
Proof.
  intros ops env p tys tbl ms;induction ms as[|m ms ih];intros out hn hr c maj hm;cbn[classesNfs]in hr.
  - inversion hr;subst;destruct c;discriminate.
  - apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst out.
    destruct c;simpl in hm.
    + inversion hm;subst;exact(hn 0 m eq_refl).
    + apply(ih rest ltac:(intros c' m' hm';exact(hn(S c')m' hm'))hrest c maj hm).
Qed.
Theorem restored_head:forall ctx e m ty,m<length(ctxNames ctx)->getAppFn e=EFVar(ctxNumParams ctx+m)ty->
  getAppFn(replaceFVars(nestHoleImg ctx[])e)=EConst(nth m(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)).
Proof.
  intros ctx e m ty hm hh;rewrite <-(mkAppN_getApp e),CrestReturnFacts.replaceFVars_apps,hh.
  cbn[replaceFVars nestHoleImg].
  assert(hlo:(ctxNumParams ctx<=?ctxNumParams ctx+m)=true)by(apply Nat.leb_le;lia).
  assert(hhi:(ctxNumParams ctx+m <? hiAt ctx 0)=true)by(apply Nat.ltb_lt;unfold hiAt;lia).
  rewrite hlo,hhi;cbn[andb];replace(ctxNumParams ctx+m-ctxNumParams ctx)with m by lia.
  rewrite !ReplacementSpines.getAppFn_apps;reflexivity.
Qed.
Theorem classLeafAt_restored:forall p ctx ms c mc leaf t ty,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->NameMap p ms->nth_error ms c=Some mc->
  t<length(ctxNames ctx)->getAppFn leaf=EFVar(ctxNumParams ctx+t)ty->
  classLeafAt mc(replaceFVars(nestHoleImg ctx[])leaf)=true->majorMember mc=Some t.
Proof.
  intros p ctx ms c mc leaf t ty hn hu hnames hm ht hhead hleaf.
  unfold classLeafAt in hleaf;rewrite(restored_head ctx leaf t ty ht hhead)in hleaf;apply Name_eqb_eq in hleaf.
  rewrite <-(hnames c mc hm),<-hleaf,<-hn;apply ConstructorBatchFacts.findNameIdx_nth;assumption.
Qed.
Theorem checked_recursive_target:forall ops env p tys ctx ms c mc tele majDom field doms leaf t ty,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->NameMap p ms->nth_error ms c=Some mc->
  t<length(ctxNames ctx)->InductiveBlocks.stripPis(length tele)field=Some(doms,leaf)->
  getAppFn leaf=EFVar(ctxNumParams ctx+t)ty->classLeafAt mc majDom=true->
  targetK53 ops env p tys mc tele majDom(replaceFVars(nestHoleImg ctx[])field)=ret true->majorMember mc=Some t.
Proof.
  intros ops env p tys ctx ms c mc tele majDom field doms leaf t ty hn hu hnames hm ht hstrip hhead hclass hk.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ hk)as[ws[leafW[n[us[vs hparts]]]]].
  destruct hparts as[hw[hh[hmaj hrest]]].
  pose proof(CrestReturnFacts.stripPis_replaceFVars _ _ _ _ hstrip(nestHoleImg ctx[]))as hs.
  rewrite hs in hw;inversion hw;subst leafW.
  change(getAppFn(replaceFVars(nestHoleImg ctx[])leaf)=EConst n us)in hh.
  pose proof(restored_head ctx leaf t ty ht hhead)as hrestored;rewrite hh in hrestored;inversion hrestored;subst n.
  unfold classLeafAt in hclass;rewrite hmaj in hclass;apply Name_eqb_eq in hclass.
  rewrite <-(hnames c mc hm),<-hclass,<-hn;apply ConstructorBatchFacts.findNameIdx_nth;assumption.
Qed.
End ClassMemberTargets.
Print Assumptions ClassMemberTargets.checked_recursive_target.
