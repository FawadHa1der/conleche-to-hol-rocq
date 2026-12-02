(** The exact semantic outcome of one literal close-loop dependency call.
    Reference order is retained; only membership is related to the row. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceUsedConstants SourceHoistNoteFold X64Words AguaL AguaLArenaMemory
 AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside.
Unset Implicit Arguments.
Module AguaLHoistCloseStepResult.
Definition Dependencies declarations current:=SourceUsedConstants.used(nth current declarations(DeclBasis BasisFalse)).
Inductive Result names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values after:Prop:=
 |result rest current references finalCount finalTable finalSeen:
   entries=rest++[current]->values=[finalCount]->
   (forall name,In name references<->In name(Dependencies declarations current))->
   Environment names levels lists graph nameTable lookup order target total declarations after->
   Ready graph nameTable finalTable finalSeen after->
   NoteState after target stack total finalCount
    (fst(SourceHoistNoteFold.notes lookup sourceIndex current references targets rest))
    (snd(SourceHoistNoteFold.notes lookup sourceIndex current references targets rest))->
   HoistFrame before after->Outside target stack total before after->
   (forall address,address<>W 73->address<>W 74->readWord after(tier0 1)address=readWord before(tier0 1)address)->
   Result names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values after.
Theorem frame names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values after:
 Result names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values after->
 HoistFrame before after/\Outside target stack total before after.
Proof. intro Step;destruct Step;split;assumption. Qed.
End AguaLHoistCloseStepResult.
Print Assumptions AguaLHoistCloseStepResult.frame.
