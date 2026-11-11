(** Exact canonical parameter annotations survive class construction,
    normal attachment and the actual class validator. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceVariableBindings SourceOpenBindings ClassParameterBindings ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMajorBindings.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceVariableBindings.
Lemma take:forall vars xs n,Forall(Known vars)xs->Forall(Known vars)(firstn n xs).
Proof. intros vars xs;induction xs;intros[|n]known;cbn[firstn];try solve[constructor];inversion known;subst;constructor;auto. Qed.
Theorem target:forall env p ctors params fvs ty major,
  Forall(Known params)fvs->Forall(Known params)(getAppArgs ty)->
  targetMajorOf env p ctors params fvs ty=ret major->Forall(Known params)(majorArgs major).
Proof.
  intros env p ctors params fvs ty major variables arguments run;unfold targetMajorOf in run;
    destruct(getAppFn ty);try discriminate;destruct(InductiveBlocks.findNameIdx _ _).
  - repeat match type of run with bind _ _=ret _=>let v:=fresh "v"in let h:=fresh "h"in apply bind_ok in run as[v[h run]]end.
    inversion run;subst major;cbn[majorArgs];apply take;exact variables.
  - repeat match type of run with bind _ _=ret _=>let v:=fresh "v"in let h:=fresh "h"in apply bind_ok in run as[v[h run]]end.
    inversion run;subst major;cbn[majorArgs];apply take;exact arguments.
Qed.
Theorem majors:forall keys ops env p ctors params ms,
  Forall(Known params)params->Forall(fun k=>Forall(Known params)(classArgs k))keys->
  classMajors ops env p ctors params keys=ret ms->Forall(fun m=>Forall(Known params)(majorArgs m))ms.
Proof.
  induction keys as[|key keys ih];intros ops env p ctors params ms known key_known run;cbn[classMajors]in run.
  - inversion run;constructor.
  - inversion key_known as[|? ? head rest];subst.
    apply bind_ok in run as[m[checked run]];apply bind_ok in run as[[][pins run]];
      apply bind_ok in run as[more[tail result]];inversion result;subst ms;constructor.
    + apply(target env p ctors params params(mkAppN(EConst(classInd key)(classLevels key))(classArgs key))m known);
        [rewrite ReplacementSpines.getAppArgs_apps;exact head|exact checked].
    + exact(ih ops env p ctors params more known rest tail).
Qed.
Theorem checked:forall ops env p params ctors rd ms,
  SourceOpenBindings.Bound params->length params=InductiveBlocks.bs_nP p->
  checkBlockClasses ops env p params ctors=ret(rd,ms)->
  Forall(fun m=>Forall(Known params)(majorArgs m))ms.
Proof.
  intros ops env p params ctors rd ms bounded count run.
  assert(known:Forall(Known params)params)by(apply Forall_forall;exact(SourceOpenBindings.self params bounded)).
  unfold checkBlockClasses in run;apply bind_ok in run as[reading[read_run run]];
    apply bind_ok in run as[keys[key_run run]];apply bind_ok in run as[majors'[major_run run]];
    apply bind_ok in run as[[][coverage result]];inversion result;subst majors'.
  exact(majors keys ops env p ctors params ms known
    (ClassParameterBindings.keys _ _ _ _ known count key_run)major_run).
Qed.
Theorem normal_forms:forall ops env p tys table ms out params,
  Forall(fun m=>Forall(Known params)(majorArgs m))ms->
  classesNfs ops env p tys table ms=ret out->Forall(fun m=>Forall(Known params)(majorArgs m))out.
Proof.
  intros ops env p tys table ms;induction ms;intros out params known run;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion known as[|? ? head rest];subst;apply bind_ok in run as[es[normalized run]];
      apply bind_ok in run as[more[tail result]];inversion result;subst out.
    constructor;[exact head|exact(IHms _ params rest tail)].
Qed.
End ClassMajorBindings.
Print Assumptions ClassMajorBindings.checked.
