(** Actual admissible occurrence coordinates for a nested frame. The
    extension law separates newly pushed group holes from inherited holes
    without identifying source name order with member coordinates. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity FlatPosMono.
Import ListNotations.
Unset Implicit Arguments.
Module NestedHolePositions.
Import BlockPositivity.
Definition arity ctx key:=nestArity ctx(keyName(holeKey key))-length(keyArgs(holeKey key)).
Definition Q ctx prog d j n:=exists i key,nestHoleAt ctx prog i=Some key /\i<d /\j=d-1-i /\n=arity ctx key.
Lemma appended:forall ctx prog news i key,
  nestHoleAt ctx(rev news++prog)i=Some key<->
  nestHoleAt ctx prog i=Some key \/exists p,nth_error news p=Some key /\i=hiAt ctx(length prog)+p.
Proof.
  intros ctx prog news i key;unfold nestHoleAt.
  rewrite rev_app_distr,rev_involutive,app_assoc.
  assert(len:length(rootHoles ctx++rev prog)=length(ctxNames ctx)+length prog).
  { unfold rootHoles;rewrite length_app,length_map,length_rev;reflexivity. }
  destruct(ctxNumParams ctx<=?i)eqn:lower.
  - apply Nat.leb_le in lower.
    destruct(lt_dec(i-ctxNumParams ctx)(length(rootHoles ctx++rev prog)))as[old|new].
    + rewrite nth_error_app1 by exact old;split;[auto|intros[found|[p[found equal]]];[exact found|]].
      unfold hiAt in equal;rewrite len in old;lia.
    + rewrite nth_error_app2 by lia.
      assert(absent:nth_error(rootHoles ctx++rev prog)(i-ctxNumParams ctx)=None)by(apply nth_error_None;lia).
      rewrite absent,len;split.
      * intro found;right;exists(i-ctxNumParams ctx-(length(ctxNames ctx)+length prog));split;[exact found|].
        unfold hiAt;rewrite len in new;lia.
      * intros[found|[p[found equal]]];[discriminate|].
        unfold hiAt in equal;replace(i-ctxNumParams ctx-(length(ctxNames ctx)+length prog))with p by lia;exact found.
  - apply Nat.leb_gt in lower;split;[discriminate|intros[found|[p[found equal]]];[discriminate|]].
    unfold hiAt in equal;lia.
Qed.
Theorem append:forall ctx prog news j n,
  Q ctx(rev news++prog)(hiAt ctx(length prog)+length news)j n<->
  (exists p key,nth_error news p=Some key /\j=length news-1-p /\n=arity ctx key) \/
  (length news<=j /\Q ctx prog(hiAt ctx(length prog))(j-length news)n).
Proof.
  intros ctx prog news j n;split.
  - intros[i[key[found[bound[pos count]]]]];apply appended in found as[old|[p[found equal]]].
    + pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i key old)as[lo hi].
      right;split;[lia|exists i,key;repeat split;try assumption;lia].
    + left;exists p,key;split;[exact found|split;[lia|exact count]].
  - intros[[p[key[found[pos count]]]]|[bound[i[key[found[hi[pos count]]]]]]].
    + assert(hp:p<length news)by(apply nth_error_Some;rewrite found;discriminate).
      exists(hiAt ctx(length prog)+p),key;split;[apply appended;right;exists p;auto|].
      repeat split;try assumption;lia.
    + exists i,key;split;[apply appended;left;exact found|].
      repeat split;try assumption;lia.
Qed.
Theorem binder:forall ctx prog d j n,hiAt ctx(length prog)<=d->
  Q ctx prog(S d)j n<->exists i,j=S i /\Q ctx prog d i n.
Proof.
  intros ctx prog d j n depth;split.
  - intros[i[key[found[bound[pos count]]]]].
    pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i key found)as[lo hi].
    exists(d-1-i);split;[lia|exists i,key;repeat split;try assumption;lia].
  - intros[p[equal[i[key[found[bound[pos count]]]]]]].
    exists i,key;repeat split;try assumption;lia.
Qed.
End NestedHolePositions.
Print Assumptions NestedHolePositions.append.
Print Assumptions NestedHolePositions.binder.
