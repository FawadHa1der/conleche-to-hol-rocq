(** Actual round-zero key collection: dense until the first gap, then sparse. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysRep ExportRoundsKeysFind.
Import ListNotations ExportRoundsKeys ExportRoundsKeysRep.
Unset Implicit Arguments.
Module ExportRoundsKeysPush.
Definition keysPush n first bound ids id:=if n=?0 then ids else match ids with
 |[]=>if id=?bound then ids else map(fun k=>first+k)(seq 0 n)++[id]
 |_=>ids++[id]end.
Definition pushed keys bound id:=mkKeys(if count keys=?0 then id else first keys)(S(count keys))
 (keysPush(count keys)(first keys)bound(ids keys)id).
Definition LastCounter(values:list nat)bound:=values=[]\/bound=S(nth(length values-1)values 0).
Lemma dense_list start values:(forall i,i<length values->nth i values 0=start+i)->
 map(fun k=>start+k)(seq 0(length values))=values.
Proof.
 intro Dense;apply nth_ext with(d:=start+0)(d':=0);[rewrite length_map,length_seq;reflexivity|].
 intros i Bound;rewrite length_map,length_seq in Bound;rewrite map_nth,seq_nth by exact Bound.
 cbn[Nat.add];symmetry;apply Dense;exact Bound.
Qed.
Theorem rep keys values bound id:Rep keys values->LastCounter values bound->Rep(pushed keys bound id)(values++[id]).
Proof.
 intros[Count Shape]Last;split.
 - cbn[pushed count];rewrite length_app;cbn[length];lia.
 - unfold ExportRoundsKeysRep.Shape in *;unfold pushed;cbn[first ids];unfold keysPush.
   destruct(count keys=?0)eqn:EmptyCount.
   + apply Nat.eqb_eq in EmptyCount;assert(Empty:values=[])by(apply length_zero_iff_nil;lia);subst values.
     destruct Shape as[[EmptyIds Dense]|[Nonempty Sparse]];[|contradiction].
     left;split;[exact EmptyIds|intros i Bound;cbn[length app]in Bound;assert(i=0)by lia;subst i;cbn[nth app];lia].
   + apply Nat.eqb_neq in EmptyCount;destruct Shape as[[EmptyIds Dense]|[Nonempty Sparse]].
     * rewrite EmptyIds;destruct(id=?bound)eqn:Next.
       -- apply Nat.eqb_eq in Next;left;split;[reflexivity|].
          intros i Bound;rewrite length_app in Bound;cbn[length]in Bound.
          destruct(Nat.lt_ge_cases i(length values)).
          ++ rewrite app_nth1 by exact H;apply Dense;exact H.
          ++ assert(i=length values)by lia;subst i;rewrite nth_middle.
             destruct Last as[Empty|Last];[subst values;cbn[length]in Count;lia|].
             rewrite Dense in Last by lia;lia.
       -- right;split.
          ++ intro Empty;apply app_eq_nil in Empty as[_ Impossible];discriminate.
          ++ rewrite Count,dense_list by exact Dense;reflexivity.
     * rewrite Sparse;destruct values as[|x xs];[contradiction|].
       right;split;[discriminate|reflexivity].
Qed.
Theorem last_source values bound:LastCounter values bound<->
 (forall i,nth_error values(length values-1)=Some i->bound=S i).
Proof.
 unfold LastCounter;split.
 - intros[Empty|Last]i Found;[subst values;discriminate|].
   apply nth_error_nth with(d:=0)in Found;rewrite Found in Last;exact Last.
 - intro Last;destruct values as[|x xs];[left;reflexivity|right].
   apply Last;apply nth_error_nth';cbn[length];lia.
Qed.
Theorem last_push values id:LastCounter(values++[id])(S id).
Proof.
 right;rewrite length_app;cbn[length];replace(length values+1-1)with(length values)by lia.
 rewrite nth_middle;reflexivity.
Qed.
Theorem below_last values bound k:ExportRoundsKeysFind.Strict values->LastCounter values bound->
 k<length values->nth k values 0<bound.
Proof.
 intros Strict[Empty|Last]Inside;[subst values;cbn in Inside;lia|].
 destruct(Nat.eq_dec k(length values-1));[subst k;lia|].
 pose proof(Strict k(length values-1)ltac:(lia)ltac:(lia));lia.
Qed.
Theorem strict_push values bound id:ExportRoundsKeysFind.Strict values->LastCounter values bound->
 (values=[]\/bound<=id)->ExportRoundsKeysFind.Strict(values++[id]).
Proof.
 intros Strict Last Fit a b Before Bound;rewrite length_app in Bound;cbn[length]in Bound.
 assert(A:a<length values)by lia;rewrite app_nth1 by exact A.
 destruct(Nat.lt_ge_cases b(length values)).
 - rewrite app_nth1 by exact H;apply Strict;assumption.
 - assert(b=length values)by lia;subst b;rewrite nth_middle.
   pose proof(below_last values bound a Strict Last A);destruct Fit;[subst values;cbn in A;lia|lia].
Qed.
End ExportRoundsKeysPush.
Print Assumptions ExportRoundsKeysPush.rep.
