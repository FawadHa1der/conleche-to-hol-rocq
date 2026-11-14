(** On actual nonoverlapping source runs, optimized page-rank lookup equals
    the source linear first-containing-run specification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportFindSome ExportRoundsRuns ExportRoundsFind ExportRoundsRunInvariant ExportRoundsPages.
Import ListNotations ExportRoundsRuns ExportRoundsRunInvariant.
Unset Implicit Arguments.
Module ExportRoundsRank.
Definition findRank rs j:=ExportFindSome.find _ _ (fun r=>rank r j)rs.
Lemma nth_present A(xs:list A)k default:k<length xs->nth_error xs k=Some(nth k xs default).
Proof.
 revert xs;induction k as[|k IH];intros[|x xs]Bound;cbn[length]in Bound;try lia;[reflexivity|].
 cbn[nth_error nth];apply IH;lia.
Qed.
Lemma other_none rs bound size j c:RunsOK rs bound size->ExportRoundsFind.Choice rs j 0(length rs)c->
 forall k,k<length rs->k<>c->rank(nth k rs default)j=None.
Proof.
 intros[Separate All][C[Good Last]]k K Different.
 destruct(rank(nth k rs default)j)as[value|]eqn:Found;[|reflexivity].
 apply rank_present in Found as[Inside Value].
 destruct(Nat.lt_ge_cases k c).
 - pose proof(separated_nth rs k c Separate H ltac:(lia))as Gap.
   pose proof(Good ltac:(lia));lia.
 - pose proof(Last k ltac:(lia)(proj1 Inside));lia.
Qed.
Theorem rank_eq A(p:ExportRoundsPages.Pages A)bound size j:RunsOK(ExportRoundsPages.runs p)bound size->
 ExportRoundsPages.rank A p j=findRank(ExportRoundsPages.runs p)j.
Proof.
 intro OK;unfold ExportRoundsPages.rank.
 destruct(length(ExportRoundsPages.runs p)<?2)eqn:Small.
 - apply Nat.ltb_lt in Small;destruct(ExportRoundsPages.runs p)as[|r[|s rs]];cbn[length]in Small;try lia.
   + reflexivity.
   + unfold findRank;cbn[ExportFindSome.find nth_error];destruct(rank r j);reflexivity.
 - apply Nat.ltb_ge in Small.
   pose proof(ExportRoundsFind.correct(ExportRoundsPages.runs p)j 0(length(ExportRoundsPages.runs p))
    (ordered _ bound size OK)ltac:(lia)ltac:(lia))as Choice.
   pose proof(proj1 Choice)as Bounds.
   rewrite nth_present with(default:=default)by lia.
   unfold findRank;apply eq_sym;apply(ExportFindSome.unique Run nat(fun r=>rank r j)(ExportRoundsPages.runs p)
     (runFind(ExportRoundsPages.runs p)j 0(length(ExportRoundsPages.runs p)))default);[lia|].
   apply(other_none _ bound size j _ OK Choice).
Qed.
Theorem get_eq A(p:ExportRoundsPages.Pages A)bound size j:RunsOK(ExportRoundsPages.runs p)bound size->
 ExportRoundsPages.get A p j=match findRank(ExportRoundsPages.runs p)j with
 |Some r=>ExportRoundsPages.atRank A p r|None=>None end.
Proof. intro OK;unfold ExportRoundsPages.get;rewrite(rank_eq A p bound size j OK);reflexivity. Qed.
End ExportRoundsRank.
Print Assumptions ExportRoundsRank.rank_eq.
Print Assumptions ExportRoundsRank.get_eq.
