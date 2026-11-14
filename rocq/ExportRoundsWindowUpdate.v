(** Installing the actual later-round outputs preserves the complete source WinInv. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsSelector ExportRoundsSegment ExportRoundsChunkTable ExportRoundsWindow
 ExportRoundsZero ExportRoundsLater ExportRoundsLaterContext ExportRoundsLate ExportRoundsChunkOffsets
 ExportRoundsAssembly ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowRound.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowRound.
Unset Implicit Arguments.
Module ExportRoundsWindowUpdate.
Lemma select_set A(Sel:Sel A)W os:ExportRoundsLaterContext.segment A Sel(ExportRoundsAssembly.setWindow W os)=
 ExportRoundsAssembly.setLate A(ExportRoundsLaterContext.segment A Sel W)(map(live A Sel)os).
Proof. destruct Sel;reflexivity. Qed.
Theorem tab_replace A s c t oldQ newQ lvs pair:TabAt A s c t oldQ->nth_error lvs c=Some pair->newQ(fst pair)(snd pair)->
 TabAt A(ExportRoundsAssembly.setLate A s lvs)c t newQ.
Proof.
 intros[[T[At[Data[Late[Slots Old]]]]]Key]Pair New;split;[|exact Key].
 exists(ExportRoundsAssembly.replace A T pair);split;[apply ExportRoundsAssembly.set_at;assumption|].
 split;[exact Data|split;[exact Late|split;[exact Slots|exact New]]].
Qed.
Theorem updated_table defaults width P bs W os A(Sel:Sel A)c b r:WinInv defaults width P bs W->
 nth_error bs c=Some b->nth_error os c=Some r->RRok defaults width P W c b r->
 TabAt A(ExportRoundsLaterContext.segment A Sel(ExportRoundsAssembly.setWindow W os))c
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))
 (ExportRoundsLate.LateOK A(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(inject A Sel)
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))).
Proof.
 intros Inv Found Result Round;rewrite select_set.
 eapply tab_replace with(pair:=live A Sel r).
 - exact(table_at defaults width P bs W A Sel c b Inv Found).
 - rewrite nth_error_map,Result;reflexivity.
 - apply good_lates;assumption.
Qed.
Theorem tables_size A(Sel:Sel A)W os:length os=length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W))->
 length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel(ExportRoundsAssembly.setWindow W os)))=
 length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment A Sel W)).
Proof. intro Size;rewrite select_set;apply ExportRoundsAssembly.set_size;rewrite length_map;exact Size. Qed.
Theorem setWindow defaults width P bs W os:WinInv defaults width P bs W->length os=ExportRoundsWindow.chunks W->
 (forall c b r,nth_error bs c=Some b->nth_error os c=Some r->RRok defaults width P W c b r)->
 WinInv defaults width P bs(ExportRoundsAssembly.setWindow W os).
Proof.
 intros Inv Length Rounds;constructor.
 - exact(count _ _ _ _ _ Inv).
 - change(length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment Name Names(ExportRoundsAssembly.setWindow W os)))=ExportRoundsWindow.chunks W).
   rewrite tables_size;[exact(name_tables _ _ _ _ _ Inv)|rewrite Length;exact(eq_sym(name_tables _ _ _ _ _ Inv))].
 - change(length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment Level Levels(ExportRoundsAssembly.setWindow W os)))=ExportRoundsWindow.chunks W).
   rewrite tables_size;[exact(level_tables _ _ _ _ _ Inv)|rewrite Length;exact(eq_sym(level_tables _ _ _ _ _ Inv))].
 - change(length(ExportRoundsSegment.tabs(ExportRoundsLaterContext.segment Expr Expressions(ExportRoundsAssembly.setWindow W os)))=ExportRoundsWindow.chunks W).
   rewrite tables_size;[exact(expr_tables _ _ _ _ _ Inv)|rewrite Length;exact(eq_sym(expr_tables _ _ _ _ _ Inv))].
 - exact(name_keys _ _ _ _ _ Inv).
 - exact(level_keys _ _ _ _ _ Inv).
 - exact(expr_keys _ _ _ _ _ Inv).
 - intros c b Found;destruct(chunk _ _ _ _ _ Inv c b Found)as[Bad[NT[LT[ET[N[L E]]]]]].
   assert(Inside:c<length os)by(rewrite Length,(count _ _ _ _ _ Inv);apply nth_error_Some;rewrite Found;discriminate).
   assert(Result:nth_error os c=Some(nth c os(ExportRoundsLater.initial W c)))by(apply nth_error_nth';exact Inside).
   pose proof(Rounds c b _ Found Result)as Round.
   split;[exact Bad|split;[eapply(updated_table defaults width P bs W os Name Names c b);eassumption|split;[eapply(updated_table defaults width P bs W os Level Levels c b);eassumption|split;[eapply(updated_table defaults width P bs W os Expr Expressions c b);eassumption|auto]]]].
 - exact(name_starts _ _ _ _ _ Inv).
 - exact(level_starts _ _ _ _ _ Inv).
 - exact(expr_starts _ _ _ _ _ Inv).
Qed.
End ExportRoundsWindowUpdate.
Print Assumptions ExportRoundsWindowUpdate.setWindow.
