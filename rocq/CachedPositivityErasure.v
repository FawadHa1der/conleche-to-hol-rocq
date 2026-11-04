(** State erasure for every positivity walk. The correspondence retains
    rejection/decline outcomes, traversal order and nested-container data. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity SourceIndex CachedState
  CachedBlockOps CachedBlockInstall CachedBlockPositivity CachedBlockErasure CachedBlockConstructorErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPositivityErasure.
Import BlockInstallation BlockPositivity CachedState CachedBlockErasure.
Module K:=CachedBlockPositivity.
Definition Walks(r:K.Walk)(p:Walk):Prop:=forall prog dep kb e st,Erases(r prog dep kb e st)(p prog dep kb e st).
Ltac step:=apply binds;[|intro].
Theorem fields:forall r p,Walks r p->forall prog base n j cur st,
  Erases(K.nestFields r prog base n j cur st)(nestFields p prog base n j cur st).
Proof.
  intros r p hr prog base n;induction n;intros j cur st;cbn[K.nestFields nestFields];[apply returns|].
  destruct cur;try apply fail;step;[apply hr|];step;[apply IHn|apply returns].
Qed.
Theorem ctors:forall ctx o env r p,(forall e,Walks(r e)(p e))->forall prog hi us ds names holes cs st,
  Erases(K.nestCtors ctx(ops o)(SourceIndex.make env)r prog hi us ds names holes cs st)
    (nestCtors ctx o env p prog hi us ds names holes cs st).
Proof.
  intros ctx o env r p hr prog hi us ds names holes cs;induction cs as[|[cv nf]cs ih];intro st;cbn[K.nestCtors nestCtors];[apply returns|].
  step;[apply guard|];step;[apply unwrap|];step;[apply infer|];step;[apply sort|].
  apply binds;[apply fields,hr|intros[ks[nds[cur st']]]].
  step;[apply guard|];step;[apply guard|];step;[apply ih|apply returns].
Qed.
Theorem frame:forall ctx o env r p,Walks r p->forall prog hi us ds np grp st,
  Erases(K.nestFrame ctx(ops o)(SourceIndex.make env)r prog hi us ds np grp st)
    (nestFrame ctx o env p prog hi us ds np grp st).
Proof.
  intros;unfold K.nestFrame,nestFrame;step;[apply infer|];step;[apply lifts|];step;[apply ctors;intro;assumption|apply returns].
Qed.
Theorem new:forall ctx o env r p,Walks r p->forall prog kb n us ds np cty st,
  Erases(K.nestContNew ctx(ops o)(SourceIndex.make env)r prog kb n us ds np cty st)
    (nestContNew ctx o env p prog kb n us ds np cty st).
Proof. intros;unfold K.nestContNew,nestContNew;step;[apply lifts|];step;[apply frame;assumption|apply returns]. Qed.
Theorem key:forall ctx o env r p,Walks r p->forall prog kb n us ds np cty st,
  Erases(K.nestContKey ctx(ops o)(SourceIndex.make env)r prog kb n us ds np cty st)
    (nestContKey ctx o env p prog kb n us ds np cty st).
Proof.
  intros;unfold K.nestContKey,nestContKey.
  destruct(existsb _ _);[apply fail|];destruct(andb _ _);[apply returns|apply new;assumption].
Qed.
Theorem cont:forall ctx o env r p,Walks r p->forall prog kb n us args st,
  Erases(K.nestCont ctx(ops o)(SourceIndex.make env)r prog kb n us args st)
    (nestCont ctx o env p prog kb n us args st).
Proof.
  intros;unfold K.nestCont,nestCont;step;[apply unwrap|];step;[apply guard|];step;[apply guard|];step;[apply guard|].
  step;[apply lifts|];step;[apply guard|apply key;assumption].
Qed.
Theorem pos:forall o env ctx fuel,Walks(K.nestPos(ops o)(SourceIndex.make env)ctx fuel)(nestPos o env ctx fuel).
Proof.
  intros o env ctx fuel;induction fuel as[|fuel ih];intros prog dep kb e st;cbn[K.nestPos nestPos];[apply fail|].
  step;[apply whnf|];destruct(negb _);[apply returns|].
  destruct a;cbn[getAppFn];try apply fail.
  - step;[apply unwrap|];step;[apply guard|apply returns].
  - step;[apply guard|];step;[apply cont;exact ih|apply returns].
  - destruct(getAppFn a1);try apply fail.
    + step;[apply unwrap|];step;[apply guard|apply returns].
    + step;[apply guard|];step;[apply cont;exact ih|apply returns].
  - step;[apply guard|];step;[apply ih|apply returns].
Qed.
Theorem root:forall o env ctx holes css st,
  Erases(K.nestRoot(ops o)(SourceIndex.make env)ctx holes css st)(nestRoot o env ctx holes css st).
Proof.
  intros o env ctx holes css;induction css as[|cs css ih];intro st;cbn[K.nestRoot nestRoot];[apply returns|].
  step;[apply ctors;intro;apply pos|];step;[apply ih|apply returns].
Qed.
Theorem seeds:forall o env ctx seeds st,
  Erases(K.nestSeeds(ops o)(SourceIndex.make env)ctx seeds st)(nestSeeds o env ctx seeds st).
Proof.
  intros o env ctx seeds;induction seeds as[|[key' np]seeds ih];intro st;cbn[K.nestSeeds nestSeeds];[apply returns|].
  step;[apply lifts|];step;[apply key,pos|apply ih].
Qed.
Theorem abstract_sorts:forall o env ctx cs os,
  Erases(K.checkAbsCtorSorts(ops o)(SourceIndex.make env)ctx cs os)(checkAbsCtorSorts o env ctx cs os).
Proof.
  intros o env ctx cs;induction cs as[|[cv nf]cs ih];intros[|[ks e]os];cbn[K.checkAbsCtorSorts checkAbsCtorSorts];try apply returns.
  step;[apply guard|];step;[apply unwrap|];step;[apply CachedBlockConstructorErasure.fields|apply ih].
Qed.
Theorem all_sorts:forall o env ctx css oss,
  Erases(K.checkAbsCtorSortsAll(ops o)(SourceIndex.make env)ctx css oss)(checkAbsCtorSortsAll o env ctx css oss).
Proof.
  intros o env ctx css;induction css as[|cs css ih];intros[|os oss];cbn[K.checkAbsCtorSortsAll checkAbsCtorSortsAll];try apply returns.
  step;[apply abstract_sorts|apply ih].
Qed.
Theorem nested:forall o env ctx css,
  Erases(K.nestedBlockPositivity(ops o)(SourceIndex.make env)ctx css)(nestedBlockPositivity o env ctx css).
Proof.
  intros;unfold K.nestedBlockPositivity,nestedBlockPositivity;step;[apply unwrap|];step;[apply lifts|];step;[apply root|apply returns].
Qed.
Theorem block:forall o env find p cvs css,
  Erases(K.checkBlockPositivity(ops o)(SourceIndex.make env)find p cvs css)(checkBlockPositivity o env find p cvs css).
Proof.
  intros;unfold K.checkBlockPositivity,checkBlockPositivity.
  apply binds;[apply lifts|intros[ctx holes]].
  step;[apply lifts|];step;[apply root|];step;[apply all_sorts|apply returns].
Qed.
End CachedPositivityErasure.
Print Assumptions CachedPositivityErasure.pos.
Print Assumptions CachedPositivityErasure.seeds.
Print Assumptions CachedPositivityErasure.block.
