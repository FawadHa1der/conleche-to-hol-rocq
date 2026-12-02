(** One physical note implements one source mark/push. Stack room follows
    from distinct marked entries and the fresh target; it is not assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistStackBounds SourceHoistNoteFold
 X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning
 AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistTargetArray AguaLHoistStackArray
 AguaLHoistNote AguaLHoistNoteDecision AguaLHoistNoteMemory AguaLHoistTargetMark.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLPrepFrontWriteMeaning
 AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistTargetArray AguaLHoistStackArray
 AguaLHoistNote AguaLHoistNoteMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteSource.
Local Opaque U W add readWord.
Theorem one m table lookup key name index current target stack count total sourceIndex sourceCurrent targets entries:
 IndexMeaning m table lookup->FrontNameMeaning m key name->SourceHoistIndex.Bounded(List.length targets)lookup->
 U index=Z.of_nat sourceIndex->U current=Z.of_nat sourceCurrent->
 (sourceIndex<List.length targets)%nat->(sourceCurrent<List.length targets)%nat->
 PreparationWorkspace m target stack total->U total=Z.of_nat(List.length targets)->
 TargetArray m target targets->StackArray m stack entries->U count=Z.of_nat(List.length entries)->
 SourceHoistStackBounds.Marked targets entries->NoDup entries->
 let next:=SourceHoistNoteFold.step sourceIndex sourceCurrent(SourceHoistIndex.get lookup name)targets entries in
 let final:=noteMemory m index current target stack count(indexResult table key)in
 TargetArray final target(fst next)/\StackArray final stack(snd next)/\
 U(noteCount m index current target count(indexResult table key))=Z.of_nat(List.length(snd next))/\
 PreparationWorkspace final target stack total.
Proof.
 intros Meaning Name Bounded Index Current IndexBound CurrentBound Geometry Total Targets Stack Count Marks Distinct.
 assert(Size:Z.of_nat(List.length targets)<wordModulus)by(rewrite <-Total;exact(proj2(U_range total))).
 pose proof(AguaLHoistNoteDecision.source_guard m table lookup key name index current target sourceIndex sourceCurrent targets
 (List.length targets)Meaning Name Bounded Index Current IndexBound CurrentBound Size eq_refl Targets)as Guard.
 change(noteGuard m index current target(indexResult table key)=
 SourceHoistNoteFold.eligible sourceIndex sourceCurrent targets(SourceHoistIndex.get lookup name))in Guard.
 unfold SourceHoistNoteFold.step;destruct(SourceHoistIndex.get lookup name)as[chosen|]eqn:Found.
 - destruct(SourceHoistNoteFold.eligible sourceIndex sourceCurrent targets(Some chosen))eqn:Active;cbn[fst snd].
   + assert(Chosen:(chosen<List.length targets)%nat)by(exact(Bounded name chosen Found)).
     pose proof(SourceHoistNoteFold.eligible_fresh sourceIndex sourceCurrent targets chosen Chosen Active)as Empty.
     pose proof(SourceHoistStackBounds.fresh_room targets entries chosen Marks Distinct Empty)as Room.
     assert(Cursor:U count<U total)by(rewrite Count,Total;lia).
     assert(Lookup:indexResult table key=indexWord chosen).
     { rewrite(lookup_meaning m table lookup key name Meaning Name),Found;reflexivity. }
     assert(Physical:noteGuard m index current target(indexWord chosen)=true).
     { rewrite <-Lookup;exact Guard. }
     rewrite Lookup,(note_mark_memory m index current target stack count chosen Physical).
     unfold noteCount;rewrite Physical,(position_word index sourceIndex Index);split.
     * apply AguaLHoistTargetMark.target_mark with(total:=total);assumption.
     * split.
       -- apply AguaLHoistStackArray.push with(total:=total);try assumption;rewrite Total;lia.
       -- split.
          ++ rewrite add_unsigned;change((U count+1)mod wordModulus=Z.of_nat(List.length(entries++[chosen]))).
             rewrite Count,length_app,Nat2Z.inj_add;cbn[List.length];apply Z.mod_small;lia.
          ++ apply note_write_geometry;exact Geometry.
   + assert(Physical:noteGuard m index current target(indexResult table key)=false).
     { exact Guard. }
     unfold noteMemory,noteCount;rewrite Physical;exact(conj Targets(conj Stack(conj Count Geometry))).
 - assert(Physical:noteGuard m index current target(indexResult table key)=false).
   { exact Guard. }
   unfold noteMemory,noteCount;rewrite Physical;exact(conj Targets(conj Stack(conj Count Geometry))).
Qed.
End AguaLHoistNoteSource.
Print Assumptions AguaLHoistNoteSource.one.
