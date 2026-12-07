mui {
  control {
    controlWord (muop(s) : effect)
  }
  sequencing {
    condition select -- code for what to check
    branch select  -- computes next
    next address
  }
}

register control {
  mode {
    transfer + alu
  }

  datapath {
    alu_op                 // which ALU operation (add/sub/and/or/…)
    (src_select , alu_source (if alu mode)) 
    dest_select (typically acc)
  }

  aux {
    shift (none | l | r ), // shift operation?
    memory (read | write | none),
    flag_update (update | keep)           // update status flags?
  }
}
