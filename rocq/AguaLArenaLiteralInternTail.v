(** Persistent-first actual interning, including both open-scratch branches
    and the closed-scratch append, refines exactly four logical outcomes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation
 AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaLiteralInternFind AguaLArenaLiteralInternPush AguaLArenaLiteralInternScratch AguaLArenaLiteralInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation
 AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternControl AguaLArenaLiteralInternFind AguaLArenaLiteralInternPush AguaLArenaLiteralInternScratch AguaLArenaLiteralInternOutcome.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternTail.
Local Opaque U W literalRawHash literalRawProbe.
Theorem literal_intern_after_miss kind p fuel findName matchName eqName pushName pb sb s on persistent scratch r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->LiteralRawStore(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactLiteralMatch kind eqName)->
 lookup p findName=Some(exactLiteralFind matchName)->lookup p pushName=Some(completeLiteralPush kind)->
 find literalRawEq persistent(kind,poolWords(heap s)(locals s 0)(locals s 1))=None->
 (on=false->exists d,literalRawProbe kind(heap s)(W 0)(locals s 0)(locals s 1)=[W 0;W 0;locals s 6;d])->
 step p(exec p fuel)(Seq(Ite universeListOpen(universeListScratch findName pushName sb)Skip)
  (Seq(universeListPushCall pushName(W 0))(universeListReturn pb)))s=Ok(r,final)->
 exists value,r=Returned[value] /\LiteralInternOutcome pb sb(kind,poolWords(heap s)(locals s 0)(locals s 1))
  (W 0)(heap s)on persistent scratch value(heap final).
Proof.
 intros Hash Rel Eq Match Find Push Missing Probe Run;pose proof Rel as[_[Open Rest]].
 cbn[step]in Run;destruct(evalC universeListOpen s)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
 assert(On:opened=on)by(apply universe_list_open_read with(s:=s);assumption).
 subst opened;destruct on.
 - destruct(step p(exec p fuel)(universeListScratch findName pushName sb)s)as[[sig after]|err]eqn:Branch;cbn[bind]in Run;[|discriminate].
   destruct(literal_intern_scratch_body kind p fuel findName matchName eqName pushName sb s true persistent scratch sig after
    Hash Rel Eq Match Find Push Branch)as[value[Signal[Hit|Pushed]]].
   + subst sig;injection Run as Signal Output;subst r final.
     exists value;split;[reflexivity|right;left;exact(conj Missing(conj eq_refl Hit))].
   + subst sig;injection Run as Signal Output;subst r final;exists value;split;[reflexivity|right;right;right].
     destruct Pushed as[Value[Miss Updated]];exact(conj Missing(conj eq_refl(conj Miss(conj Value Updated)))).
 - cbn[step bind]in Run.
   destruct(step p(exec p fuel)(universeListPushCall pushName(W 0))s)as[[sig after]|err]eqn:Allocated;cbn[bind]in Run;[|discriminate].
   destruct(Probe eq_refl)as[d MissProbe].
   destruct(literal_intern_push_call_persistent kind p fuel pushName s persistent scratch d sig after Hash Rel MissProbe Push Allocated)
   as[Signal[Index Updated]].
   subst sig;rewrite universe_list_return,Index in Run;injection Run as Signal Output;subst r final.
   exists(add pb(count(constructorSchema CLit)(heap s)(W 0)));split;[reflexivity|right;right;left].
   exact(conj Missing(conj eq_refl(conj eq_refl Updated))).
Qed.
Theorem literal_intern_tail kind p fuel findName matchName eqName pushName pb sb s on persistent scratch r final:
 locals s 2=literalRawHash(kind,poolWords(heap s)(locals s 0)(locals s 1))->LiteralRawStore(heap s)on persistent scratch->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactLiteralMatch kind eqName)->
 lookup p findName=Some(exactLiteralFind matchName)->lookup p pushName=Some(completeLiteralPush kind)->
 step p(exec p fuel)(universeListInternTail findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\LiteralInternOutcome pb sb(kind,poolWords(heap s)(locals s 0)(locals s 1))
  (W 0)(heap s)on persistent scratch value(heap final).
Proof.
 intros Hash Rel Eq Match Find Push Run;pose proof Rel as[_[_[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold universeListInternTail in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(universeListFindCall findName(W 0))s)as[[sig mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(literal_intern_find_call kind p fuel findName matchName eqName(W 0)s persistent sig mid Hash Eq Match Find Persistent Layout0 Call)
 as[values[Signal[Output[Probe Result]]]].
 subst sig mid;destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
 - rewrite universe_list_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
   exists(add pb i);split;[reflexivity|left;exists i;exact(conj eq_refl(conj Found eq_refl))].
 - rewrite universe_list_hit_zero in Run by reflexivity;cbn[bind]in Run.
   set(ready:=setLocs s[4%nat;5%nat;6%nat;7%nat][W 0;W 0;j;d])in *.
   apply(literal_intern_after_miss kind p fuel findName matchName eqName pushName pb sb ready on persistent scratch r final
    Hash Rel Eq Match Find Push Missing).
   + intro Closed;exists d;symmetry;exact Probe.
   + exact Run.
Qed.
End AguaLArenaLiteralInternTail.
Print Assumptions AguaLArenaLiteralInternTail.literal_intern_tail.
