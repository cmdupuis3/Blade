"""The two failures of the package: a program that does not compile, and a call that fails."""


class BladeError(RuntimeError):
    """A Blade failure at run time.

    code     the diagnostic code, `BL8011` (`blade explain`-able)
    message  the sentence without the code
    where    `file.blade:line`, or "" when the check is the boundary's own
    trace    the Blade functions that were running, innermost first
    """

    def __init__(self, code, message, where="", trace=()):
        super().__init__(code, message, where, tuple(trace))
        self.code = code
        self.message = message
        self.where = where
        self.trace = tuple(trace)

    def __str__(self):
        text = f"[{self.code}] {self.message}" if self.code else self.message
        if self.where:
            text += f"\n  at {self.where}"
        if self.trace:
            text += f"\n  in {' < '.join(self.trace)}"
        return text


class BladeCompileError(BladeError):
    """The Blade compiler refused the program. `message` is its full report, source lines included."""

    def __str__(self):
        return self.message
