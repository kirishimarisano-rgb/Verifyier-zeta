// RBAC Permission State Machine Specification
// Roles:   0 = Guest, 1 = Viewer, 2 = Editor, 3 = Admin
// Actions: 0 = Read,  1 = Write,  2 = Delete, 3 = GrantAdmin

struct Session {
    user_id: u32,
    role: u32,
    locked: bool,
    failed_attempts: u32,
}

spec fn valid_role(r: u32) -> bool {
    r <= 3
}

spec fn valid_action(a: u32) -> bool {
    a <= 3
}

spec fn valid_session(s: Session) -> bool {
    valid_role(s.role)
    && s.failed_attempts <= 5
    && (s.failed_attempts == 5 ==> s.locked)
}

spec fn can_perform(role: u32, action: u32) -> bool {
    (action == 0 && role >= 1)
    || (action == 1 && role >= 2)
    || (action == 2 && role >= 3)
    || (action == 3 && role >= 3)
}

fn check_permission(s: Session, action: u32) -> bool
    requires {
        valid_session(s);
        valid_action(action);
    }
    ensures {
        result == (!s.locked && can_perform(s.role, action));
        result ==> !s.locked;
        s.role == 0 ==> !result;
    };

fn record_auth_failure(mut s: Session) -> Session
    requires {
        valid_session(s);
    }
    ensures {
        valid_session(result);
        result.user_id == old(s.user_id);
        result.role == old(s.role);
        old(s.failed_attempts) < 5 ==> result.failed_attempts == old(s.failed_attempts) + 1;
        old(s.failed_attempts) == 5 ==> result.failed_attempts == 5;
        result.failed_attempts == 5 ==> result.locked;
        old(s.locked) ==> result.locked;
    };

fn escalate_role(actor: Session, mut target: Session, new_role: u32) -> Session
    requires {
        valid_session(actor);
        valid_session(target);
        valid_role(new_role);
    }
    ensures {
        valid_session(result);
        result.user_id == old(target.user_id);
        result.locked == old(target.locked);
        result.failed_attempts == old(target.failed_attempts);
        (!actor.locked && actor.role == 3) ==> result.role == new_role;
        (actor.locked || actor.role < 3) ==> result.role == old(target.role);
    };
