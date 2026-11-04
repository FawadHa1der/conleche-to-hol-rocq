(** The shared-state WF-operation certificate pipeline. Variant failure
    continues with its actual resulting cache; a query error propagates.
    Type pins, spelling and applied proof terms are checked in source order. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall NatOperationChecks NatWfChecks SourceIndex
  CachedState CachedCoreCalls CachedDeclarationChecks CachedWfPins.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfChecks.
Import BlockInstallation CachedState CachedDeclarationChecks NatOperationChecks NatWfChecks.
Fixpoint certificates r fe c value stmts proofs:CheckCM bool:=match stmts,proofs with
  |[],[]=>retC true
  |(hyps,eqE)::rest,proof::prest=>if CachedWfPins.certGuard fe c value hyps eqE proof then
    let applied:=divModCertApplied(substConstAll c value proof)(map(substConst0 c value)hyps)in
    bindC(CachedCoreCalls.infer r 4 applied)(fun tp=>
    bindC(CachedCoreCalls.defeq r 4 tp(substConst0 c value eqE))(fun ok=>
      if ok then certificates r fe c value rest prest else retC false))
    else retC false
  |_,_=>retC false end.
Fixpoint types r fe pins:CheckCM bool:=match pins with
  |[]=>retC true|(n,ty)::rest=>bindC(CachedCoreCalls.defeq r 0(CachedWfPins.typeStored fe n)ty)
    (fun ok=>if ok then types r fe rest else retC false)end.
Definition variant r fe c value ps:CheckCM bool:=
  bindC(types r fe(divModTypePins ps c))(fun okTypes=>if okTypes then
    bindC(CachedCoreCalls.defeq r 0 value(divModDeclPin ps c))(fun okPin=>if okPin then
      certificates r fe c value(divModCertStmts c)(divModCertProofs ps c)else retC false)
    else retC false).
Fixpoint loop r fe c value pins:CheckCM unit:=match pins with
  |[]=>lift(fail Unsupported NativeNatUnsupported)
  |ps::rest=>if CachedWfPins.pinGuard ps fe c &&CachedWfPins.certsGuard ps fe c value then
    bindC(variant r fe c value ps)(fun ok=>if ok then retC tt else loop r fe c value rest)
    else loop r fe c value rest end.
Definition check r pins fe after c:CheckCM unit:=
  if CachedWfPins.envGuard after c then match SourceIndex.find after c with
    |Some(CIDefn _ value _)=>loop r fe c value pins
    |_=>lift(fail Internal NativeNatUnsupported)end
  else lift(fail Unsupported NativeNatUnsupported).
Theorem type_cons:forall r fe n ty rest s out,
  types r fe((n,ty)::rest)s=ret(true,out)->exists post,
    CachedCoreCalls.defeq r 0(CachedWfPins.typeStored fe n)ty s=ret(true,post)/\types r fe rest post=ret(true,out).
Proof.
  intros r fe n ty rest s out h;cbn[types]in h;apply bind_run in h as[ok[post[he h]]].
  destruct ok;[exists post;auto|discriminate].
Qed.
Theorem selected:forall r pins fe c value s out,
  loop r fe c value pins s=ret(tt,out)->exists ps start post,
    In ps pins /\CachedWfPins.pinGuard ps fe c=true /\CachedWfPins.certsGuard ps fe c value=true /\
    variant r fe c value ps start=ret(true,post) /\out=post.
Proof.
  intros r pins;induction pins as[|ps rest ih];intros fe c value s out h;[discriminate|].
  cbn[loop]in h;destruct(CachedWfPins.pinGuard ps fe c &&CachedWfPins.certsGuard ps fe c value)eqn:hg.
  - apply andb_true_iff in hg as[hp hc];apply bind_run in h as[ok[post[ha h]]].
    destruct ok.
    + inversion h;subst out;exists ps,s,post;split;[left;reflexivity|split;[exact hp|split;[exact hc|split;[exact ha|reflexivity]]]].
    + destruct(ih fe c value post out h)as[p[start[endp[hin hr]]]];exists p,start,endp;split;[right;exact hin|exact hr].
  - destruct(ih fe c value s out h)as[p[start[endp[hin hr]]]];exists p,start,endp;split;[right;exact hin|exact hr].
Qed.
End CachedWfChecks.
Print Assumptions CachedWfChecks.selected.
