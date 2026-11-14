(** The source schedule-independent inductive Good invariant. It is generated
    by actual successful entry builders and earlier readable references. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsPages ExportRoundsCounters
 ExportRoundsCounterOrder ExportRoundBuilders ExportRoundsTagged.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged.
Unset Implicit Arguments.
Module ExportRoundsGood.
Record WCtx:=mkWCtx{prior:ExportRoundsPages.Prior;start:ExportRoundsCounters.Ctr;records:list LineRec}.
Definition ctr G p:=ctrAt(start G)(records G)p.
Definition Allowed G p t j:=j<atTable(start G)t\/j<atTable(ctr G p)t.
Inductive Good(G:WCtx):nat->TV->Prop:=
 |GoodPrior:forall t j v,j<atTable(start G)t->tableAt(ExportRoundsPages.tabs(prior G))t j=Some v->Good G j v
 |GoodLine:forall Err(bad:Err)p j r t v(Lk:ExportRoundBuilders.Lk Err),
  nth_error(records G)p=Some r->idAt t r=Some j->
  (forall t' i w,lkAt Err Lk t' i=Some w->Good G i w)->
  (forall t' i w,lkAt Err Lk t' i=Some w->Allowed G p t' i)->
  lineVal Err bad Lk r=Some(inr v)->Good G j v.
Record GoodTabs G T:Prop:=mkGoodTabs{
 increasing:ExportRoundsCounters.Increasing(start G)(records G);
 keep:forall t j,j<atTable(start G)t->tableAt T t j=tableAt(ExportRoundsPages.tabs(prior G))t j;
 good:forall t j v,atTable(start G)t<=j->tableAt T t j=Some v->Good G j v;
 full:forall t p r j,nth_error(records G)p=Some r->idAt t r=Some j->exists v,tableAt T t j=Some v}.
Definition BoundBefore G t j n:=forall q r,nth_error(records G)q=Some r->idAt t r=Some j->q<n.
Definition Has T j v:=tableAt T(tag v)j=Some v.
Definition GoodPrefix G T n:=forall j v,Good G j v->BoundBefore G(tag v)j n->Has T j v.
Theorem ext_cut G T Err Lk p:GoodTabs G T->
 (forall t j v,lkAt Err Lk t j=Some v->Allowed G p t j)->
 (forall t j v,lkAt Err Lk t j=Some v->tableAt T t j=Some v)->
 ExtAt Err ExportC.Failure Lk(ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T(ctr G p))).
Proof.
 intros GT Range Answers t j v Found;rewrite cut.
 assert(Bound:j<atTable(ctr G p)t).
 { destruct(Range t j v Found);[pose proof(ge_start(start G)(records G)(increasing G T GT)p t);unfold ctr;lia|assumption]. }
 assert(Test:(j<?atTable(ctr G p)t)=true)by(apply Nat.ltb_lt;exact Bound).
 rewrite Test;apply Answers;exact Found.
Qed.
Theorem reference_before G T p t j:GoodTabs G T->Allowed G p t j->BoundBefore G t j p.
Proof.
 intros GT Range q r Found Id;destruct Range as[Low|Low].
 - pose proof(binding(start G)(records G)q r t j(increasing G T GT)Found Id)as[Bound Next].
   pose proof(ge_start(start G)(records G)(increasing G T GT)q t);lia.
 - apply before with(c:=start G)(records:=records G)(r:=r)(t:=t)(j:=j);[apply(increasing G T GT)|exact Found|exact Id|exact Low].
Qed.
Theorem refs_ext G T n Err Lk p:GoodTabs G T->GoodPrefix G T n->p<=n->
 (forall t j v,lkAt Err Lk t j=Some v->Good G j v)->
 (forall t j v,lkAt Err Lk t j=Some v->Allowed G p t j)->
 ExtAt Err ExportC.Failure Lk(ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T(ctr G p))).
Proof.
 intros GT IH Before Values Range;apply ext_cut;[exact GT|exact Range|].
 intros t j v Found;pose proof(lookup_type Err Lk t j v Found)as Tag.
 assert(H:Has T j v).
 { apply IH;[apply Values with(t:=t);exact Found|].
   rewrite Tag;intros q r Q Id;pose proof(reference_before G T p t j GT(Range t j v Found)q r Q Id);lia. }
 unfold Has in H;rewrite Tag in H;exact H.
Qed.
Theorem good_line G T n p r t j v:GoodTabs G T->GoodPrefix G T n->p<=n->
 nth_error(records G)p=Some r->idAt t r=Some j->Good G j v->tag v=t->
 lineVal ExportC.Failure(ExportC.ParseFailure ExportC.InvalidStringLiteral)
 (ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T(ctr G p)))r=Some(inr v).
Proof.
 intros GT IH Before Found Id HG Tag.
 destruct HG as[t0 j0 v0 Low Prior|Err bad p0 j0 r0 t0 v0 Lk Found0 Id0 Values Range Run].
 - pose proof(table_type(ExportRoundsPages.tabs(prior G))t0 j0 v0 Prior)as Tag0.
   rewrite Tag in Tag0;subst t0.
   pose proof(binding(start G)(records G)p r t j0(increasing G T GT)Found Id)as[Bound Next].
   pose proof(ge_start(start G)(records G)(increasing G T GT)p t);lia.
 - pose proof(line_type Err bad Lk r0 t0 j0 v0 Id0 Run)as Tag0.
   rewrite Tag in Tag0;subst t0.
   assert(Pos:p0=p)by(eapply unique;[exact(increasing G T GT)|exact Found0|exact Found|exact Id0|exact Id]).
   subst p0;rewrite Found in Found0;inversion Found0;subst r0.
   apply line_mono with(Err:=Err)(bad:=bad)(a:=Lk);[eapply refs_ext;eassumption|exact Run].
Qed.
End ExportRoundsGood.
Print Assumptions ExportRoundsGood.good_line.
